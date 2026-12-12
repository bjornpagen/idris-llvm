// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Standalone production CLI driver (`idris-ml-run`) for executing declarative
// Metal ML execution plans with resident lifecycle accounting and live hardware
// self-verification.
#include "MetalSession.h"
#include "Plan.h"

#include <fcntl.h>
#include <unistd.h>

#include <algorithm>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

using namespace idris::ml;

double toMiB(uint64_t bytes) {
  return static_cast<double>(bytes) / (1024.0 * 1024.0);
}

inline uint16_t f32ToBf16(float x) {
  uint32_t u = std::bit_cast<uint32_t>(x);
  if ((u & 0x7FFFFFFFu) > 0x7F800000u) {
    return static_cast<uint16_t>((u >> 16u) | 0x0040u);
  }
  const uint32_t lsb = (u >> 16u) & 1u;
  u += 0x7FFFu + lsb;
  return static_cast<uint16_t>(u >> 16u);
}

inline float bf16ToF32(uint16_t b) {
  return std::bit_cast<float>(static_cast<uint32_t>(b) << 16u);
}

void printDeviceInfo(const DeviceInfo& d) {
  std::cout << "[device] name=\"" << d.name << "\""
            << " registry_id=0x" << std::hex << d.registry_id << std::dec
            << " unified=" << (d.has_unified_memory ? "true" : "false")
            << " working_set=" << std::fixed << std::setprecision(1)
            << toMiB(d.recommended_max_working_set_bytes) << " MiB"
            << " max_buf=" << toMiB(d.max_buffer_length) << " MiB"
            << " max_tg_mem=" << d.max_threadgroup_memory_length << " B"
            << " families=[Apple7:" << (d.supports_apple7 ? 1 : 0)
            << ",Apple8:" << (d.supports_apple8 ? 1 : 0)
            << ",Apple9:" << (d.supports_apple9 ? 1 : 0)
            << ",Metal3:" << (d.supports_metal3 ? 1 : 0) << "]\n";
}

void printCallMetrics(std::string_view label, const CallMetrics& m) {
  std::cout << "[" << label << "]"
            << " allocs=" << m.allocations_made
            << " bytes_alloc=" << m.bytes_allocated
            << " compiles=" << m.compilations_made
            << " weight_xfer=" << m.weight_bytes_transferred
            << " h2d=" << m.host_to_device_bytes
            << " d2h=" << m.device_to_host_bytes
            << " cmdbufs=" << m.command_buffers_submitted
            << " dispatches=" << m.kernel_dispatches
            << " skipped_empty=" << m.kernels_skipped_empty
            << " cpu_waits=" << m.cpu_waits
            << " compile_ms=" << std::fixed << std::setprecision(3)
            << m.compile_ms << " gpu_ms=" << m.gpu_completed_ms
            << " wall_ms=" << m.host_wall_ms
            << " phys_footprint=" << std::setprecision(2)
            << toMiB(m.phys_footprint_bytes) << " MiB"
            << " (peak=" << toMiB(m.phys_footprint_peak_bytes) << " MiB)\n";
}

bool readFileBytes(const std::filesystem::path& path,
                   std::vector<uint8_t>& out, std::string& err) {
  std::ifstream ifs(path, std::ios::binary | std::ios::ate);
  if (!ifs) {
    err = "cannot open file: " + path.string();
    return false;
  }
  const std::streamoff sz = ifs.tellg();
  if (sz < 0) {
    err = "cannot determine size of file: " + path.string();
    return false;
  }
  ifs.seekg(0, std::ios::beg);
  out.resize(static_cast<size_t>(sz));
  if (sz > 0 && !ifs.read(reinterpret_cast<char*>(out.data()), sz)) {
    err = "failed reading bytes from: " + path.string();
    return false;
  }
  return true;
}

bool writeFileBytes(const std::filesystem::path& path,
                    std::span<const uint8_t> data, std::string& err) {
  std::ofstream ofs(path, std::ios::binary);
  if (!ofs) {
    err = "cannot open output file: " + path.string();
    return false;
  }
  if (!data.empty()) {
    ofs.write(reinterpret_cast<const char*>(data.data()),
              static_cast<std::streamsize>(data.size()));
    if (!ofs) {
      err = "failed writing bytes to: " + path.string();
      return false;
    }
  }
  return true;
}

// ---------------------------------------------------------------------------
// Live M2 Max Self-Verification Suite (All 5 Wave 2 Execution Pillars)
// ---------------------------------------------------------------------------

int verifyCheck(bool cond, std::string_view check_name,
                const std::string& detail) {
  if (!cond) {
    std::cerr << "idris-ml-run: fatal: self-verify [" << check_name
              << "] FAILED: " << detail << "\n";
    return 1;
  }
  return 0;
}

int runSelfVerify(const std::filesystem::path& shader_dir,
                  const std::optional<std::filesystem::path>& shard_path) {
  std::cout << "=== idris-ml-run live Metal self-verification ===\n";
  const PhysFootprintSample fp_start = sampleProcessPhysFootprint();
  std::cout << "[mem] start phys_footprint=" << std::fixed
            << std::setprecision(2) << toMiB(fp_start.current_bytes)
            << " MiB (peak=" << toMiB(fp_start.lifetime_peak_bytes)
            << " MiB)\n";

  // -------------------------------------------------------------------------
  // Pillar 1 & 4: Dynamic Extents, 4-Field Refusals, M=0 Skip, K=0 Seed Init
  // Uses real emitted `row_sum_warp_17x1027_f32.metal` (dynamic M, N).
  // -------------------------------------------------------------------------
  const std::filesystem::path row_sum_msl =
      shader_dir / "row_sum_warp_17x1027_f32.metal";
  {
    std::cout << "\n--- [1/4] Strict Extent Resolution, Refusals, M=0 Skip & "
                 "K=0 Seed Init ---\n";
    constexpr uint64_t kMaxM = 32;
    constexpr uint64_t kMaxN = 1027;
    std::ostringstream plan_txt;
    plan_txt << "plan\tdynamic_row_sum_verify\n"
             << "extent\tM\n"
             << "extent\tN\n"
             << "alloc\tin_x\tcaller_input\t" << (kMaxM * kMaxN * 4u)
             << "\t16\tcaller\n"
             << "alloc\tout_y\tcaller_output\t" << (kMaxM * 4u)
             << "\t16\tcaller\n"
             << "view\tv_in\tin_x\tf32\t" << kMaxM << "\t" << kMaxN << "\t"
             << kMaxN << "\t1\t0\t0\n"
             << "view\tv_out\tout_y\tf32\t" << kMaxM << "\t1\t1\t1\t0\t0\n"
             << "kernel\trow_sum\t" << row_sum_msl.string()
             << "\trow_sum_warp_17x1027_f32\tstrict_order\twarp_per_row\t"
                "dyn_f32\textent:M:div:8;const:1;const:1\t256x1x1\t0\t-\t"
                "buf:0:v_in:r,buf:1:v_out:w,ext:2:i64:M,ext:3:i64:N\n";

    auto vp = parseExecutionPlan(plan_txt.str(), shader_dir);
    if (!vp) {
      std::cerr << "idris-ml-run: fatal: " << formatError(vp.error()) << "\n";
      return 1;
    }

    auto sess_res = MetalSession::create(std::move(*vp));
    if (!sess_res) {
      std::cerr << "idris-ml-run: fatal: " << formatError(sess_res.error())
                << "\n";
      return 1;
    }
    MetalSession sess = std::move(*sess_res);
    printDeviceInfo(sess.deviceInfo());

    const AllocIdx in_idx = *sess.plan().findAlloc("in_x");
    const AllocIdx out_idx = *sess.plan().findAlloc("out_y");

    // 1a. Negative extent -> ErrorRule::NegativeExtent
    {
      CallInputs ci;
      ci.extents = ExtentValues::forPlan(sess.plan());
      ci.extents.setByName(sess.plan(), "M", -1);
      ci.extents.setByName(sess.plan(), "N", 16);
      const auto r = sess.execute(ci);
      if (verifyCheck(!r.has_value() &&
                          r.error().why == ErrorRule::NegativeExtent,
                      "negative_extent",
                      r ? "unexpected success" : formatError(r.error()))) {
        return 1;
      }
      std::cout << "  [pass] negative_extent refused: "
                << formatError(r.error()) << "\n";
    }

    // 1b. Missing extent -> ErrorRule::MissingExtent
    {
      CallInputs ci;
      ci.extents = ExtentValues::forPlan(sess.plan());
      ci.extents.setByName(sess.plan(), "N", 16);
      const auto r = sess.execute(ci);
      if (verifyCheck(!r.has_value() &&
                          r.error().why == ErrorRule::MissingExtent,
                      "missing_extent",
                      r ? "unexpected success" : formatError(r.error()))) {
        return 1;
      }
      std::cout << "  [pass] missing_extent refused: " << formatError(r.error())
                << "\n";
    }

    // 1c. Overflow extent -> ErrorRule::OverflowExtent
    {
      CallInputs ci;
      ci.extents = ExtentValues::forPlan(sess.plan());
      ci.extents.setByName(sess.plan(), "M", int64_t{1} << 36);
      ci.extents.setByName(sess.plan(), "N", 16);
      const auto r = sess.execute(ci);
      if (verifyCheck(!r.has_value() &&
                          r.error().why == ErrorRule::OverflowExtent,
                      "overflow_extent",
                      r ? "unexpected success" : formatError(r.error()))) {
        return 1;
      }
      std::cout << "  [pass] overflow_extent refused: "
                << formatError(r.error()) << "\n";
    }

    // 1d. Unresolved axis -> ErrorRule::UnresolvedExtent
    {
      std::ostringstream bad_txt;
      bad_txt << "plan\tunresolved_test\n"
              << "alloc\ta\tcaller_input\t64\t16\tcaller\n"
              << "view\tva\ta\tf32\t16\t1\t1\t1\t0\t0\n"
              << "kernel\tk\t" << row_sum_msl.string()
              << "\trow_sum_warp_17x1027_f32\tstrict_order\ts\tc\t"
                 "unresolved;const:1;const:1\t256x1x1\t0\t-\tbuf:0:va:r\n";
      auto bad_plan = parseExecutionPlan(bad_txt.str(), shader_dir);
      if (verifyCheck(bad_plan.has_value(), "unresolved_plan_parse",
                      bad_plan ? "" : formatError(bad_plan.error()))) {
        return 1;
      }
      const auto bad_disp =
          resolvePlanDispatches(*bad_plan, ExtentValues::forPlan(*bad_plan));
      if (verifyCheck(!bad_disp.has_value() &&
                          bad_disp.error().why == ErrorRule::UnresolvedExtent,
                      "unresolved_extent",
                      bad_disp ? "unexpected success"
                               : formatError(bad_disp.error()))) {
        return 1;
      }
      std::cout << "  [pass] unresolved_extent refused: "
                << formatError(bad_disp.error()) << "\n";
    }

    // 1e. Legitimate zero output extent M=0 -> skips GPU dispatch cleanly!
    {
      CallInputs ci;
      ci.extents = ExtentValues::forPlan(sess.plan());
      ci.extents.setByName(sess.plan(), "M", 0);
      ci.extents.setByName(sess.plan(), "N", 1027);
      const auto m = sess.execute(ci);
      if (verifyCheck(m.has_value() && m->kernel_dispatches == 0u &&
                          m->kernels_skipped_empty == 1u &&
                          m->command_buffers_submitted == 0u &&
                          m->cpu_waits == 0u,
                      "zero_m_skip",
                      m ? "bad counters" : formatError(m.error()))) {
        return 1;
      }
      printCallMetrics("M=0 skip", *m);
    }

    // 1f. Legitimate zero reduction extent K/N=0 (M=16) -> dispatches seed
    //     initialization (overwrites poisoned output with exact 0.0f)!
    {
      std::vector<float> poison(16u, -32768.0f);
      std::vector<float> out_k0(16u, -32768.0f);
      CallInputs ci;
      ci.extents = ExtentValues::forPlan(sess.plan());
      ci.extents.setByName(sess.plan(), "M", 16);
      ci.extents.setByName(sess.plan(), "N", 0);
      // Pre-poison out_y via caller_inputs (allowed since role is caller_output)
      ci.caller_inputs.push_back(BufferUpload{
          out_idx,
          std::span<const uint8_t>(
              reinterpret_cast<const uint8_t*>(poison.data()),
              poison.size() * sizeof(float)),
      });
      ci.caller_outputs.push_back(BufferDownload{
          out_idx,
          std::span<uint8_t>(reinterpret_cast<uint8_t*>(out_k0.data()),
                             out_k0.size() * sizeof(float)),
      });
      const auto m = sess.execute(ci);
      if (verifyCheck(m.has_value() && m->kernel_dispatches == 1u &&
                          m->command_buffers_submitted == 1u &&
                          m->cpu_waits == 1u,
                      "zero_k_seed_dispatch",
                      m ? "bad counters" : formatError(m.error()))) {
        return 1;
      }
      for (size_t i = 0; i < out_k0.size(); ++i) {
        if (verifyCheck(std::bit_cast<uint32_t>(out_k0[i]) == 0u,
                        "zero_k_seed_value",
                        "row " + std::to_string(i) + " != +0.0f")) {
          return 1;
        }
      }
      printCallMetrics("K=0 seed init", *m);
    }

    // 1g. Two dynamic calls with different runtime shapes (17x1027 -> 13x513)
    //     proving 0 recompilations & 0 reallocations on shape change!
    for (int step = 0; step < 2; ++step) {
      const uint64_t curM = (step == 0) ? 17u : 13u;
      const uint64_t curN = (step == 0) ? 1027u : 513u;
      std::vector<float> x(curM * curN, 0.0f);
      std::vector<float> ref(curM, 0.0f);
      for (uint64_t r = 0; r < curM; ++r) {
        float acc = 0.0f;
        for (uint64_t c = 0; c < curN; ++c) {
          // Exact integers in [-3, +3] so parallel reduction matches sequentially bit-for-bit.
          const float v = static_cast<float>(
              static_cast<int>((r * 7u + c * 3u + static_cast<uint64_t>(step)) % 7u) - 3);
          x[r * curN + c] = v;
          acc += v;
        }
        ref[r] = acc;
      }
      std::vector<float> out(curM, -32768.0f);
      CallInputs ci;
      ci.extents = ExtentValues::forPlan(sess.plan());
      ci.extents.setByName(sess.plan(), "M", static_cast<int64_t>(curM));
      ci.extents.setByName(sess.plan(), "N", static_cast<int64_t>(curN));
      ci.caller_inputs.push_back(BufferUpload{
          in_idx,
          std::span<const uint8_t>(reinterpret_cast<const uint8_t*>(x.data()),
                                   x.size() * sizeof(float)),
      });
      ci.caller_outputs.push_back(BufferDownload{
          out_idx,
          std::span<uint8_t>(reinterpret_cast<uint8_t*>(out.data()),
                             out.size() * sizeof(float)),
      });
      const auto m = sess.execute(ci);
      if (verifyCheck(m.has_value(), "dyn_row_sum",
                      m ? "" : formatError(m.error()))) {
        return 1;
      }
      if (verifyCheck(m->allocations_made == 0u && m->compilations_made == 0u &&
                          m->command_buffers_submitted == 1u &&
                          m->kernel_dispatches == 1u && m->cpu_waits == 1u,
                      "dyn_row_sum_cache_hit",
                      "expected 0 allocs and 0 compiles for dynamic extent change")) {
        return 1;
      }
      for (uint64_t r = 0; r < curM; ++r) {
        if (verifyCheck(std::bit_cast<uint32_t>(out[r]) ==
                            std::bit_cast<uint32_t>(ref[r]),
                        "dyn_row_sum_bit_exact",
                        "row " + std::to_string(r) + " got " +
                            std::to_string(out[r]) + " ref " +
                            std::to_string(ref[r]))) {
          return 1;
        }
      }
      printCallMetrics(step == 0 ? "dyn 17x1027" : "dyn 13x513", *m);
    }
  }

  // -------------------------------------------------------------------------
  // Pillar 2, 3, 4, 5: 2-Kernel Tied-Weight Batched DAG (Call 1 vs Call 2)
  //   k0 (proj_fwd):      Y_mid[256,2816] (bf16) = X_in[256,2816] @ W[2816,2816]
  //   k1 (proj_tied_rev): Z_out[256,2816] (f32)  = Y_mid[256,2816] @ W^T[2816,2816]
  //   W_tied_rev is AliasOf(W_fwd, 0) -> ONE MTLBuffer, ZERO copy!
  //   Uses REAL emitted idris-llvm Metal 3.2 simdgroup_matrix shaders!
  // -------------------------------------------------------------------------
  {
    std::cout << "\n--- [2/4] Tied-Weight 2-Kernel Batched DAG (Call 1 vs Call "
                 "2, Bit-Exact) ---\n";
    constexpr uint64_t M = 256u;
    constexpr uint64_t D = 2816u;
    const std::filesystem::path fwd_msl =
        shader_dir / "dense_cast_256x2816x2816_bf16_to_bf16.metal";
    const std::filesystem::path rev_msl =
        shader_dir / "dense_bt_256x2816x2816_bf16_f32.metal";

    std::ostringstream plan_txt;
    plan_txt << "plan\ttied_weight_2kernel_chain\n"
             << "alloc\tW_fwd\treadonly_weight\t" << (D * D * 2u)
             << "\t256\tcaller\n"
             << "alloc\tW_tied_rev\treadonly_weight\t" << (D * D * 2u)
             << "\t256\talias:W_fwd+0\n"
             << "alloc\tX_in\tcaller_input\t" << (M * D * 2u)
             << "\t256\tcaller\n"
             << "alloc\tY_mid\tscratch_workspace\t" << (M * D * 2u)
             << "\t256\tzero\n"
             << "alloc\tZ_out\tcaller_output\t" << (M * D * 4u)
             << "\t256\tcaller\n"
             << "view\tv_W_fwd\tW_fwd\tbf16\t" << D << "\t" << D << "\t" << D
             << "\t1\t0\t0\n"
             << "view\tv_W_rev\tW_tied_rev\tbf16\t" << D << "\t" << D << "\t"
             << D << "\t1\t0\t1\n"
             << "view\tv_X\tX_in\tbf16\t" << M << "\t" << D << "\t" << D
             << "\t1\t0\t0\n"
             << "view\tv_Y\tY_mid\tbf16\t" << M << "\t" << D << "\t" << D
             << "\t1\t0\t0\n"
             << "view\tv_Z\tZ_out\tf32\t" << M << "\t" << D << "\t" << D
             << "\t1\t0\t0\n"
             << "kernel\tproj_fwd\t" << fwd_msl.string()
             << "\tdense_cast_256x2816x2816_bf16_to_bf16\trelaxed_mma\t"
                "mma_64x64x32\t256x2816x2816_bf16\tconst:44;const:4;const:1\t"
                "128x1x1\t0\t-\tbuf:0:v_X:r,buf:1:v_W_fwd:r,buf:2:v_Y:w\n"
             << "kernel\tproj_tied_rev\t" << rev_msl.string()
             << "\tdense_bt_256x2816x2816_bf16_f32\trelaxed_mma\t"
                "mma_64x64x32_bt\t256x2816x2816_bf16_bt\tconst:44;const:4;"
                "const:1\t128x1x1\t0\tproj_fwd\tbuf:0:v_Y:r,buf:1:v_W_rev:r,"
                "buf:2:v_Z:w\n";

    auto vp = parseExecutionPlan(plan_txt.str(), shader_dir);
    if (!vp) {
      std::cerr << "idris-ml-run: fatal: " << formatError(vp.error()) << "\n";
      return 1;
    }
    if (verifyCheck(vp->physicalBuffers().size() == 4u, "tied_phys_count",
                    "expected 4 physical buffers for 5 logical allocs (1 alias)")) {
      return 1;
    }

    auto sess_res = MetalSession::create(std::move(*vp));
    if (!sess_res) {
      std::cerr << "idris-ml-run: fatal: " << formatError(sess_res.error())
                << "\n";
      return 1;
    }
    MetalSession sess = std::move(*sess_res);

    const AllocIdx w_fwd_idx = *sess.plan().findAlloc("W_fwd");
    const AllocIdx w_rev_idx = *sess.plan().findAlloc("W_tied_rev");
    const AllocIdx x_idx = *sess.plan().findAlloc("X_in");
    const AllocIdx z_idx = *sess.plan().findAlloc("Z_out");

    // Construct sparse exact-integer BF16 weight matrix W[2816, 2816] (4
    // non-zero entries per row/col with values in {-2, -1, +1, +2}) so every
    // partial sum in Y_mid (BF16) and Z_out (FP32) is 100% exact in IEEE-754
    // regardless of MMA tile reduction order -> 0 ULP bit-exact CPU oracle!
    std::vector<uint16_t> W(D * D, 0u);
    std::vector<std::vector<std::pair<uint32_t, float>>> W_rows(D);
    for (uint32_t r = 0; r < D; ++r) {
      for (uint32_t s = 0; s < 4u; ++s) {
        const uint32_t c = (r * 13u + s * 701u + 17u) % static_cast<uint32_t>(D);
        const float val = ((r + s) & 1u) ? -1.0f : 1.0f;
        // Avoid duplicate columns in the same row.
        bool dup = false;
        for (const auto& kv : W_rows[r]) {
          if (kv.first == c) dup = true;
        }
        if (!dup) {
          W[static_cast<size_t>(r) * D + c] = f32ToBf16(val);
          W_rows[r].emplace_back(c, val);
        }
      }
    }

    auto buildInputAndRef = [&](int call_seed, std::vector<uint16_t>& X,
                                std::vector<float>& Z_ref) {
      X.assign(M * D, 0u);
      std::vector<float> Y_ref(M * D, 0.0f);
      // 4 active columns per row of X with exact small integer values in {-2,-1,1,2}.
      for (uint32_t r = 0; r < M; ++r) {
        for (uint32_t t = 0; t < 4u; ++t) {
          const uint32_t k =
              (r * 29u + t * 509u + static_cast<uint32_t>(call_seed) * 131u) %
              static_cast<uint32_t>(D);
          const float xv = (t == 0u) ? 2.0f : ((t & 1u) ? -1.0f : 1.0f);
          X[static_cast<size_t>(r) * D + k] = f32ToBf16(xv);
        }
        // Y_ref[r, :] = X[r, :] @ W
        for (uint32_t k = 0; k < D; ++k) {
          const uint16_t xb = X[static_cast<size_t>(r) * D + k];
          if (xb == 0u) continue;
          const float xf = bf16ToF32(xb);
          for (const auto& [col, wf] : W_rows[k]) {
            Y_ref[static_cast<size_t>(r) * D + col] += xf * wf;
          }
        }
      }
      // Round Y_ref through BF16 (matching dense_cast output) and compute
      // Z_ref[r, n] = sum_k Y_bf16[r, k] * W[n, k] (transposed W^T).
      Z_ref.assign(M * D, 0.0f);
      for (uint32_t r = 0; r < M; ++r) {
        for (uint32_t n = 0; n < D; ++n) {
          float acc = 0.0f;
          for (const auto& [k, wf] : W_rows[n]) {
            const float yf = bf16ToF32(f32ToBf16(Y_ref[static_cast<size_t>(r) * D + k]));
            acc += yf * wf;
          }
          Z_ref[static_cast<size_t>(r) * D + n] = acc;
        }
      }
    };

    std::vector<uint16_t> X1, X2;
    std::vector<float> Z1_ref, Z2_ref;
    buildInputAndRef(1, X1, Z1_ref);
    buildInputAndRef(2, X2, Z2_ref);
    std::vector<float> Z1_gpu(M * D, -32768.0f);
    std::vector<float> Z2_gpu(M * D, -32768.0f);

    // Call 1: allocates resident buffers once, compiles 2 pipelines once,
    // uploads W once, runs 2-kernel DAG in ONE command buffer (cpu_waits=1).
    {
      CallInputs ci;
      ci.extents = ExtentValues::forPlan(sess.plan());
      ci.initial_weights.push_back(BufferUpload{
          w_fwd_idx,
          std::span<const uint8_t>(reinterpret_cast<const uint8_t*>(W.data()),
                                   W.size() * sizeof(uint16_t)),
      });
      ci.caller_inputs.push_back(BufferUpload{
          x_idx,
          std::span<const uint8_t>(reinterpret_cast<const uint8_t*>(X1.data()),
                                   X1.size() * sizeof(uint16_t)),
      });
      ci.caller_outputs.push_back(BufferDownload{
          z_idx,
          std::span<uint8_t>(reinterpret_cast<uint8_t*>(Z1_gpu.data()),
                             Z1_gpu.size() * sizeof(float)),
      });
      const auto m1 = sess.execute(ci);
      if (verifyCheck(m1.has_value(), "tied_call1",
                      m1 ? "" : formatError(m1.error()))) {
        return 1;
      }
      printCallMetrics("Call 1 (cold)", *m1);

      const void* id_fwd = sess.nativeBufferIdentity(w_fwd_idx);
      const void* id_rev = sess.nativeBufferIdentity(w_rev_idx);
      std::cout << "  [tied] W_fwd id<MTLBuffer>=" << id_fwd
                << " == W_tied_rev id<MTLBuffer>=" << id_rev
                << " (phys_bufs=" << sess.physicalBufferCount()
                << ", weight_role_bytes="
                << sess.allocatedBytesForRole(BufferRole::ReadOnlyWeight)
                << " B)\n";

      if (verifyCheck(id_fwd != nullptr && id_fwd == id_rev,
                      "tied_same_mtlbuffer",
                      "AliasOf views did not share identical id<MTLBuffer>")) {
        return 1;
      }
      if (verifyCheck(m1->allocations_made == 4u &&
                          m1->compilations_made == 2u &&
                          m1->weight_bytes_transferred == D * D * 2u &&
                          m1->command_buffers_submitted == 1u &&
                          m1->kernel_dispatches == 2u && m1->cpu_waits == 1u,
                      "call1_counters",
                      "Call 1 counters violated bind/allocate/compile/batch contract")) {
        return 1;
      }

      uint64_t bit_mismatches = 0;
      uint64_t nonzeros = 0;
      for (size_t i = 0; i < Z1_gpu.size(); ++i) {
        if (Z1_ref[i] != 0.0f) ++nonzeros;
        if (std::bit_cast<uint32_t>(Z1_gpu[i]) !=
            std::bit_cast<uint32_t>(Z1_ref[i])) {
          ++bit_mismatches;
        }
      }
      std::cout << "  [verify Call 1] elems=" << Z1_gpu.size()
                << " nonzeros=" << nonzeros
                << " bit_mismatches=" << bit_mismatches << "\n";
      if (verifyCheck(bit_mismatches == 0u && nonzeros > 0u,
                      "call1_bit_exact",
                      "bit_mismatches=" + std::to_string(bit_mismatches))) {
        return 1;
      }
    }

    // Call 2: NEW caller input X2, ZERO allocations, ZERO compilations,
    // ZERO weight transfer, ONE command buffer, 2 dispatches, 1 CPU wait!
    {
      CallInputs ci;
      ci.extents = ExtentValues::forPlan(sess.plan());
      ci.caller_inputs.push_back(BufferUpload{
          x_idx,
          std::span<const uint8_t>(reinterpret_cast<const uint8_t*>(X2.data()),
                                   X2.size() * sizeof(uint16_t)),
      });
      ci.caller_outputs.push_back(BufferDownload{
          z_idx,
          std::span<uint8_t>(reinterpret_cast<uint8_t*>(Z2_gpu.data()),
                             Z2_gpu.size() * sizeof(float)),
      });
      const auto m2 = sess.execute(ci);
      if (verifyCheck(m2.has_value(), "tied_call2",
                      m2 ? "" : formatError(m2.error()))) {
        return 1;
      }
      printCallMetrics("Call 2 (warm)", *m2);

      if (verifyCheck(m2->allocations_made == 0u && m2->bytes_allocated == 0u &&
                          m2->compilations_made == 0u &&
                          m2->compile_ms == 0.0 &&
                          m2->weight_bytes_transferred == 0u &&
                          m2->command_buffers_submitted == 1u &&
                          m2->kernel_dispatches == 2u && m2->cpu_waits == 1u,
                      "call2_counters",
                      "Call 2 violated zero-alloc/zero-compile/zero-weight-xfer contract")) {
        return 1;
      }

      uint64_t bit_mismatches = 0;
      uint64_t diff_from_call1 = 0;
      for (size_t i = 0; i < Z2_gpu.size(); ++i) {
        if (std::bit_cast<uint32_t>(Z2_gpu[i]) !=
            std::bit_cast<uint32_t>(Z2_ref[i])) {
          ++bit_mismatches;
        }
        if (std::bit_cast<uint32_t>(Z2_gpu[i]) !=
            std::bit_cast<uint32_t>(Z1_gpu[i])) {
          ++diff_from_call1;
        }
      }
      std::cout << "  [verify Call 2] elems=" << Z2_gpu.size()
                << " diff_vs_call1=" << diff_from_call1
                << " bit_mismatches=" << bit_mismatches << "\n";
      if (verifyCheck(bit_mismatches == 0u && diff_from_call1 > 0u,
                      "call2_bit_exact",
                      "bit_mismatches=" + std::to_string(bit_mismatches))) {
        return 1;
      }

      // Inspect compiled pipeline diagnostics captured from Metal reflection.
      for (KernelIdx k = 0; k < sess.plan().kernels().size(); ++k) {
        const auto pi = sess.pipelineInfo(k);
        if (verifyCheck(pi.has_value(), "pipeline_info", "missing pipeline info")) {
          return 1;
        }
        std::cout << "  [pipeline] kernel=" << pi->kernel_id
                  << " sha256=" << pi->cache_key.msl_sha256.substr(0, 12)
                  << "... max_tg_threads="
                  << pi->max_total_threads_per_threadgroup
                  << " simd_width=" << pi->thread_execution_width
                  << " static_tg_mem=" << pi->static_threadgroup_memory_length
                  << "B\n";
      }

      // Verify ReadOnlyWeight immutability guard refuses Call 2 re-upload.
      CallInputs bad_ci;
      bad_ci.extents = ExtentValues::forPlan(sess.plan());
      bad_ci.initial_weights.push_back(BufferUpload{
          w_fwd_idx,
          std::span<const uint8_t>(reinterpret_cast<const uint8_t*>(W.data()),
                                   W.size() * sizeof(uint16_t)),
      });
      const auto bad_r = sess.execute(bad_ci);
      if (verifyCheck(!bad_r.has_value() &&
                          bad_r.error().why == ErrorRule::ReadOnlyWriteViolation,
                      "weight_immutability",
                      bad_r ? "allowed weight overwrite"
                            : formatError(bad_r.error()))) {
        return 1;
      }
      std::cout << "  [pass] resident weight immutability enforced: "
                << formatError(bad_r.error()) << "\n";
    }
  }

  // -------------------------------------------------------------------------
  // Pillar 2b: Scratch Reuse Proof (Disjoint Chain Pools vs Concurrent Does Not)
  // -------------------------------------------------------------------------
  {
    std::cout << "\n--- [3/4] Proof-Carrying Scratch Reuse vs Non-Alias "
                 "Check ---\n";
    std::ostringstream txt;
    txt << "plan\tscratch_reuse_proof\n"
        << "alloc\tS_early\tscratch_workspace\t4096\t16\tzero\n"
        << "alloc\tS_late\tscratch_workspace\t8192\t16\tzero\n"
        << "alloc\tS_parallel\tscratch_workspace\t4096\t16\tzero\n"
        << "view\tv_early\tS_early\tf32\t1024\t1\t1\t1\t0\t0\n"
        << "view\tv_late\tS_late\tf32\t2048\t1\t1\t1\t0\t0\n"
        << "view\tv_par\tS_parallel\tf32\t1024\t1\t1\t1\t0\t0\n"
        << "kernel\tk0\t" << row_sum_msl.string()
        << "\trow_sum_warp_17x1027_f32\tstrict_order\ts\tc\tconst:1;const:1;"
           "const:1\t32x1x1\t0\t-\tbuf:0:v_early:w\n"
        << "kernel\tk1\t" << row_sum_msl.string()
        << "\trow_sum_warp_17x1027_f32\tstrict_order\ts\tc\tconst:1;const:1;"
           "const:1\t32x1x1\t0\tk0\tbuf:0:v_late:w\n"
        << "kernel\tk_par\t" << row_sum_msl.string()
        << "\trow_sum_warp_17x1027_f32\tstrict_order\ts\tc\tconst:1;const:1;"
           "const:1\t32x1x1\t0\t-\tbuf:0:v_par:w\n";

    auto vp = parseExecutionPlan(txt.str(), shader_dir);
    if (!vp) {
      std::cerr << "idris-ml-run: fatal: " << formatError(vp.error()) << "\n";
      return 1;
    }
    const AllocIdx a_early = *vp->findAlloc("S_early");
    const AllocIdx a_late = *vp->findAlloc("S_late");
    const AllocIdx a_par = *vp->findAlloc("S_parallel");
    const PhysBufIdx p_early = vp->resolvedAllocs()[a_early].phys_buf_idx;
    const PhysBufIdx p_late = vp->resolvedAllocs()[a_late].phys_buf_idx;
    const PhysBufIdx p_par = vp->resolvedAllocs()[a_par].phys_buf_idx;

    if (verifyCheck(p_early == p_late && p_early != p_par &&
                        vp->physicalBuffers().size() == 2u &&
                        vp->physicalBuffers()[p_early].byte_size == 8192u,
                    "scratch_pool_proof",
                    "disjoint scratch must pool (8192B), concurrent must stay distinct")) {
      return 1;
    }
    std::cout << "  [pass] S_early & S_late (k0->k1) pooled into phys_buf["
              << p_early << "] (" << vp->physicalBuffers()[p_early].byte_size
              << " B); concurrent S_parallel kept distinct in phys_buf[" << p_par
              << "] (" << vp->physicalBuffers()[p_par].byte_size << " B)\n";
  }

  // -------------------------------------------------------------------------
  // Pillar 2c & 5: Real DiffusionGemma-26B Safetensors Header-Verified Direct
  //                pread Slice Load into Resident Metal Buffer + GPU Matmul!
  // -------------------------------------------------------------------------
  if (shard_path.has_value()) {
    std::cout << "\n--- [4/4] Real DiffusionGemma-26B Safetensors Slice "
                 "Direct Load & Live GPU Matmul ---\n";
    constexpr std::string_view kTensorName =
        "model.decoder.layers.0.self_attn.q_proj.weight";
    const auto st_info = inspectSafetensorsTensor(*shard_path, kTensorName);
    if (!st_info) {
      std::cerr << "idris-ml-run: fatal: " << formatError(st_info.error())
                << "\n";
      return 1;
    }
    std::cout << "  [safetensors] tensor=" << st_info->tensor_name
              << " dtype=" << dtypeInfo(st_info->dtype).name << " shape=[";
    for (size_t i = 0; i < st_info->shape.size(); ++i) {
      if (i > 0u) std::cout << ",";
      std::cout << st_info->shape[i];
    }
    std::cout << "] file_offset=" << st_info->file_offset
              << " bytes=" << st_info->byte_length << " (" << std::fixed
              << std::setprecision(2) << toMiB(st_info->byte_length)
              << " MiB of " << toMiB(st_info->file_size) << " MiB shard)\n";

    const PhysFootprintSample fp_before = sampleProcessPhysFootprint();
    constexpr uint64_t M = 256u;
    constexpr uint64_t D = 2816u;
    const std::filesystem::path rev_msl =
        shader_dir / "dense_bt_256x2816x2816_bf16_f32.metal";

    // Allocate the full real [4096, 2816] BF16 q_proj weight directly via
    // safetensors header-verified pread, and bind a zero-copy AliasOf view of
    // its first [2816, 2816] rows to dense_bt_256x2816x2816_bf16_f32!
    std::ostringstream plan_txt;
    plan_txt << "plan\tdiffusiongemma_qproj_real_slice\n"
             << "alloc\tq_proj_full\treadonly_weight\t" << st_info->byte_length
             << "\t256\tsafetensors:" << shard_path->string() << "#"
             << kTensorName << "\n"
             << "alloc\tq_proj_2816\treadonly_weight\t" << (D * D * 2u)
             << "\t256\talias:q_proj_full+0\n"
             << "alloc\tX_act\tcaller_input\t" << (M * D * 2u)
             << "\t256\tcaller\n"
             << "alloc\tQ_out\tcaller_output\t" << (M * D * 4u)
             << "\t256\tcaller\n"
             << "view\tv_W\tq_proj_2816\tbf16\t" << D << "\t" << D << "\t" << D
             << "\t1\t0\t1\n"
             << "view\tv_X\tX_act\tbf16\t" << M << "\t" << D << "\t" << D
             << "\t1\t0\t0\n"
             << "view\tv_Q\tQ_out\tf32\t" << M << "\t" << D << "\t" << D
             << "\t1\t0\t0\n"
             << "kernel\tq_proj_bt\t" << rev_msl.string()
             << "\tdense_bt_256x2816x2816_bf16_f32\trelaxed_mma\t"
                "mma_64x64x32_bt\t256x2816x2816_bf16_bt\tconst:44;const:4;"
                "const:1\t128x1x1\t0\t-\tbuf:0:v_X:r,buf:1:v_W:r,buf:2:v_Q:w\n";

    auto vp = parseExecutionPlan(plan_txt.str(), shader_dir);
    if (!vp) {
      std::cerr << "idris-ml-run: fatal: " << formatError(vp.error()) << "\n";
      return 1;
    }
    auto sess_res = MetalSession::create(std::move(*vp));
    if (!sess_res) {
      std::cerr << "idris-ml-run: fatal: " << formatError(sess_res.error())
                << "\n";
      return 1;
    }
    MetalSession sess = std::move(*sess_res);
    const AllocIdx w_full_idx = *sess.plan().findAlloc("q_proj_full");
    const AllocIdx w_sub_idx = *sess.plan().findAlloc("q_proj_2816");
    const AllocIdx x_idx = *sess.plan().findAlloc("X_act");
    const AllocIdx q_idx = *sess.plan().findAlloc("Q_out");

    // Create deterministic BF16 activation input X_act[256, 2816].
    std::vector<uint16_t> X_act(M * D, 0u);
    for (uint64_t r = 0; r < M; ++r) {
      for (uint64_t k = 0; k < D; ++k) {
        const float v =
            static_cast<float>(static_cast<int>((r * 31u + k * 17u) % 9u) - 4) *
            0.125f;
        X_act[r * D + k] = f32ToBf16(v);
      }
    }
    std::vector<float> Q1(M * D, -32768.0f);
    std::vector<float> Q2(M * D, -32768.0f);

    CallInputs ci1;
    ci1.extents = ExtentValues::forPlan(sess.plan());
    ci1.caller_inputs.push_back(BufferUpload{
        x_idx,
        std::span<const uint8_t>(reinterpret_cast<const uint8_t*>(X_act.data()),
                                 X_act.size() * sizeof(uint16_t)),
    });
    ci1.caller_outputs.push_back(BufferDownload{
        q_idx,
        std::span<uint8_t>(reinterpret_cast<uint8_t*>(Q1.data()),
                           Q1.size() * sizeof(float)),
    });
    const auto m1 = sess.execute(ci1);
    if (verifyCheck(m1.has_value(), "safetensors_call1",
                    m1 ? "" : formatError(m1.error()))) {
      return 1;
    }
    printCallMetrics("Real q_proj Call 1", *m1);

    // Bit-for-bit verification of resident Metal buffer head & tail against
    // independent raw pread on the 4.73 GB safetensors shard!
    const auto w_span = sess.readAllocationBytes(w_full_idx);
    if (verifyCheck(w_span.has_value() &&
                        w_span->size() == st_info->byte_length &&
                        sess.nativeBufferIdentity(w_full_idx) ==
                            sess.nativeBufferIdentity(w_sub_idx),
                    "safetensors_buf_identity",
                    "resident q_proj buffer span or alias mismatch")) {
      return 1;
    }
    {
      const int fd = ::open(shard_path->c_str(), O_RDONLY);
      if (verifyCheck(fd >= 0, "shard_open", "cannot reopen shard")) return 1;
      std::vector<uint8_t> head(4096u, 0u);
      std::vector<uint8_t> tail(4096u, 0u);
      const ssize_t r1 =
          ::pread(fd, head.data(), head.size(),
                  static_cast<off_t>(st_info->file_offset));
      const ssize_t r2 = ::pread(
          fd, tail.data(), tail.size(),
          static_cast<off_t>(st_info->file_offset + st_info->byte_length -
                             tail.size()));
      ::close(fd);
      const bool head_ok =
          r1 == static_cast<ssize_t>(head.size()) &&
          std::memcmp(head.data(), w_span->data(), head.size()) == 0;
      const bool tail_ok =
          r2 == static_cast<ssize_t>(tail.size()) &&
          std::memcmp(tail.data(),
                      w_span->data() + (w_span->size() - tail.size()),
                      tail.size()) == 0;
      if (verifyCheck(head_ok && tail_ok, "safetensors_raw_bytes",
                      "resident MTLBuffer bytes differ from safetensors shard")) {
        return 1;
      }
    }

    // Verify 32 sample outputs across rows/cols against independent FP64 CPU dot.
    const auto* W_bf16 = reinterpret_cast<const uint16_t*>(w_span->data());
    double max_abs_err = 0.0;
    uint64_t nan_inf = 0;
    for (float v : Q1) {
      if (!std::isfinite(v)) ++nan_inf;
    }
    for (uint64_t s = 0; s < 32u; ++s) {
      const uint64_t r = (s * 7u) % M;
      const uint64_t n = (s * 83u) % D;
      double acc = 0.0;
      for (uint64_t k = 0; k < D; ++k) {
        acc += static_cast<double>(bf16ToF32(X_act[r * D + k])) *
               static_cast<double>(bf16ToF32(W_bf16[n * D + k]));
      }
      max_abs_err = std::max(max_abs_err,
                             std::abs(static_cast<double>(Q1[r * D + n]) - acc));
    }

    // Call 2 with scaled input -> 0 allocations, 0 compilations, 0 weight transfer!
    for (uint16_t& b : X_act) {
      b = f32ToBf16(bf16ToF32(b) * 0.5f);
    }
    CallInputs ci2;
    ci2.extents = ExtentValues::forPlan(sess.plan());
    ci2.caller_inputs.push_back(BufferUpload{
        x_idx,
        std::span<const uint8_t>(reinterpret_cast<const uint8_t*>(X_act.data()),
                                 X_act.size() * sizeof(uint16_t)),
    });
    ci2.caller_outputs.push_back(BufferDownload{
        q_idx,
        std::span<uint8_t>(reinterpret_cast<uint8_t*>(Q2.data()),
                           Q2.size() * sizeof(float)),
    });
    const auto m2 = sess.execute(ci2);
    if (verifyCheck(m2.has_value() && m2->allocations_made == 0u &&
                        m2->compilations_made == 0u &&
                        m2->weight_bytes_transferred == 0u &&
                        m2->command_buffers_submitted == 1u &&
                        m2->kernel_dispatches == 1u && m2->cpu_waits == 1u,
                    "safetensors_call2",
                    m2 ? "Call 2 counters violated reuse contract"
                       : formatError(m2.error()))) {
      return 1;
    }
    printCallMetrics("Real q_proj Call 2", *m2);

    const uint64_t delta_fp =
        m2->phys_footprint_bytes > fp_before.current_bytes
            ? (m2->phys_footprint_bytes - fp_before.current_bytes)
            : 0u;
    std::cout << "  [verify real q_proj] head/tail 4KiB=BIT_EXACT"
              << " nan_inf=" << nan_inf
              << " sample32_max_abs_err=" << std::scientific
              << std::setprecision(3) << max_abs_err << std::fixed
              << " delta_phys_footprint=" << std::setprecision(2)
              << toMiB(delta_fp) << " MiB (vs shard "
              << toMiB(st_info->file_size) << " MiB)\n";
    if (verifyCheck(nan_inf == 0u && max_abs_err < 1e-3 &&
                        delta_fp < uint64_t{256} * 1024u * 1024u,
                    "safetensors_real_verify",
                    "numeric error or excessive footprint loading 22 MiB slice")) {
      return 1;
    }
  }

  std::cout << "\n=== ALL SELF-VERIFICATION CHECKS PASSED ===\n";
  return 0;
}

void printUsage(const char* prog) {
  std::cerr
      << "Usage:\n"
      << "  " << prog
      << " --plan <plan.tsv> [--extent NAME=VAL]... [--weight ID=FILE]...\n"
      << "     [--input ID=FILE]... [--output ID=FILE]... [--calls N] [--prepare]\n"
      << "  " << prog << " --device-info\n"
      << "  " << prog << " --inspect-safetensors <shard.safetensors> <tensor_name>\n"
      << "  " << prog
      << " --self-verify --shader-dir <dir> [--safetensors-shard <shard.safetensors>]\n";
}

}  // namespace

int main(int argc, char** argv) {
  if (argc < 2) {
    printUsage(argv[0]);
    return 2;
  }

  std::optional<std::filesystem::path> plan_path;
  std::vector<std::pair<std::string, int64_t>> cli_extents;
  std::vector<std::pair<std::string, std::filesystem::path>> cli_inputs;
  std::vector<std::pair<std::string, std::filesystem::path>> cli_weights;
  std::vector<std::pair<std::string, std::filesystem::path>> cli_outputs;
  int calls = 1;
  bool do_prepare = false;
  bool device_info_only = false;
  bool self_verify = false;
  std::optional<std::filesystem::path> shader_dir;
  std::optional<std::filesystem::path> shard_path;
  std::optional<std::pair<std::filesystem::path, std::string>> inspect_st;

  auto splitEq = [](std::string_view sv)
      -> std::optional<std::pair<std::string_view, std::string_view>> {
    const size_t eq = sv.find('=');
    if (eq == std::string_view::npos || eq == 0u || eq + 1u >= sv.size()) {
      return std::nullopt;
    }
    return std::make_pair(sv.substr(0, eq), sv.substr(eq + 1u));
  };

  for (int i = 1; i < argc; ++i) {
    const std::string_view arg(argv[i]);
    if (arg == "--plan" && i + 1 < argc) {
      plan_path = std::filesystem::path(argv[++i]);
    } else if (arg == "--extent" && i + 1 < argc) {
      const auto kv = splitEq(argv[++i]);
      if (!kv) {
        std::cerr << "idris-ml-run: invalid --extent, expected NAME=VAL\n";
        return 2;
      }
      char* end = nullptr;
      const std::string val_s(kv->second);
      const long long v = std::strtoll(val_s.c_str(), &end, 10);
      if (end != val_s.c_str() + val_s.size()) {
        std::cerr << "idris-ml-run: invalid integer in --extent\n";
        return 2;
      }
      cli_extents.emplace_back(std::string(kv->first), static_cast<int64_t>(v));
    } else if (arg == "--input" && i + 1 < argc) {
      const auto kv = splitEq(argv[++i]);
      if (!kv) {
        std::cerr << "idris-ml-run: invalid --input, expected ID=FILE\n";
        return 2;
      }
      cli_inputs.emplace_back(std::string(kv->first),
                              std::filesystem::path(kv->second));
    } else if (arg == "--weight" && i + 1 < argc) {
      const auto kv = splitEq(argv[++i]);
      if (!kv) {
        std::cerr << "idris-ml-run: invalid --weight, expected ID=FILE\n";
        return 2;
      }
      cli_weights.emplace_back(std::string(kv->first),
                               std::filesystem::path(kv->second));
    } else if (arg == "--output" && i + 1 < argc) {
      const auto kv = splitEq(argv[++i]);
      if (!kv) {
        std::cerr << "idris-ml-run: invalid --output, expected ID=FILE\n";
        return 2;
      }
      cli_outputs.emplace_back(std::string(kv->first),
                               std::filesystem::path(kv->second));
    } else if (arg == "--calls" && i + 1 < argc) {
      calls = std::atoi(argv[++i]);
      if (calls < 1) {
        std::cerr << "idris-ml-run: --calls must be >= 1\n";
        return 2;
      }
    } else if (arg == "--prepare") {
      do_prepare = true;
    } else if (arg == "--device-info") {
      device_info_only = true;
    } else if (arg == "--self-verify") {
      self_verify = true;
    } else if (arg == "--shader-dir" && i + 1 < argc) {
      shader_dir = std::filesystem::path(argv[++i]);
    } else if (arg == "--safetensors-shard" && i + 1 < argc) {
      shard_path = std::filesystem::path(argv[++i]);
    } else if (arg == "--inspect-safetensors" && i + 2 < argc) {
      const std::filesystem::path sp(argv[++i]);
      const std::string tn(argv[++i]);
      inspect_st = std::make_pair(sp, tn);
    } else {
      std::cerr << "idris-ml-run: unknown or incomplete option '" << arg
                << "'\n";
      printUsage(argv[0]);
      return 2;
    }
  }

  if (inspect_st) {
    const auto info =
        inspectSafetensorsTensor(inspect_st->first, inspect_st->second);
    if (!info) {
      std::cerr << "idris-ml-run: fatal: " << formatError(info.error()) << "\n";
      return 1;
    }
    std::cout << "tensor=" << info->tensor_name
              << "\tdtype=" << dtypeInfo(info->dtype).name << "\tshape=";
    for (size_t i = 0; i < info->shape.size(); ++i) {
      if (i > 0u) std::cout << 'x';
      std::cout << info->shape[i];
    }
    std::cout << "\tfile_offset=" << info->file_offset
              << "\tbytes=" << info->byte_length
              << "\tshard_bytes=" << info->file_size << "\n";
    return 0;
  }

  if (device_info_only) {
    ExecutionPlan empty;
    empty.name = "device_probe";
    auto vp = ValidatedPlan::finalize(std::move(empty));
    if (!vp) {
      std::cerr << "idris-ml-run: fatal: " << formatError(vp.error()) << "\n";
      return 1;
    }
    auto sess = MetalSession::create(std::move(*vp));
    if (!sess) {
      std::cerr << "idris-ml-run: fatal: " << formatError(sess.error()) << "\n";
      return 1;
    }
    printDeviceInfo(sess->deviceInfo());
    return 0;
  }

  if (self_verify) {
    if (!shader_dir) {
      std::cerr << "idris-ml-run: --self-verify requires --shader-dir <dir>\n";
      return 2;
    }
    return runSelfVerify(*shader_dir, shard_path);
  }

  if (!plan_path) {
    std::cerr << "idris-ml-run: missing --plan <plan.tsv>\n";
    printUsage(argv[0]);
    return 2;
  }

  auto vp = parseExecutionPlanFile(*plan_path);
  if (!vp) {
    std::cerr << "idris-ml-run: fatal: " << formatError(vp.error()) << "\n";
    return 1;
  }
  auto sess_res = MetalSession::create(std::move(*vp));
  if (!sess_res) {
    std::cerr << "idris-ml-run: fatal: " << formatError(sess_res.error())
              << "\n";
    return 1;
  }
  MetalSession sess = std::move(*sess_res);
  printDeviceInfo(sess.deviceInfo());

  if (do_prepare) {
    const auto pm = sess.prepare();
    if (!pm) {
      std::cerr << "idris-ml-run: fatal: " << formatError(pm.error()) << "\n";
      return 1;
    }
    printCallMetrics("prepare", *pm);
  }

  ExtentValues ext = ExtentValues::forPlan(sess.plan());
  for (const auto& [k, v] : cli_extents) {
    if (!ext.setByName(sess.plan(), k, v)) {
      std::cerr << "idris-ml-run: fatal: unknown extent '" << k
                << "' for plan '" << sess.plan().name() << "'\n";
      return 1;
    }
  }

  std::vector<std::pair<AllocIdx, std::vector<uint8_t>>> weight_payloads;
  for (const auto& [id, file] : cli_weights) {
    const auto aidx = sess.plan().findAlloc(id);
    if (!aidx) {
      std::cerr << "idris-ml-run: fatal: unknown --weight alloc '" << id
                << "'\n";
      return 1;
    }
    std::vector<uint8_t> bytes;
    std::string io_err;
    if (!readFileBytes(file, bytes, io_err)) {
      std::cerr << "idris-ml-run: fatal: " << io_err << "\n";
      return 1;
    }
    weight_payloads.emplace_back(*aidx, std::move(bytes));
  }

  std::vector<std::pair<AllocIdx, std::vector<uint8_t>>> input_payloads;
  for (const auto& [id, file] : cli_inputs) {
    const auto aidx = sess.plan().findAlloc(id);
    if (!aidx) {
      std::cerr << "idris-ml-run: fatal: unknown --input alloc '" << id
                << "'\n";
      return 1;
    }
    std::vector<uint8_t> bytes;
    std::string io_err;
    if (!readFileBytes(file, bytes, io_err)) {
      std::cerr << "idris-ml-run: fatal: " << io_err << "\n";
      return 1;
    }
    input_payloads.emplace_back(*aidx, std::move(bytes));
  }

  struct OutputSlot {
    AllocIdx alloc_idx = 0;
    std::filesystem::path path;
    std::vector<uint8_t> buf;
  };
  std::vector<OutputSlot> output_slots;
  for (const auto& [id, file] : cli_outputs) {
    const auto aidx = sess.plan().findAlloc(id);
    if (!aidx) {
      std::cerr << "idris-ml-run: fatal: unknown --output alloc '" << id
                << "'\n";
      return 1;
    }
    output_slots.push_back(OutputSlot{
        *aidx, file,
        std::vector<uint8_t>(
            static_cast<size_t>(sess.plan().allocations()[*aidx].byte_size),
            0u)});
  }

  for (int c = 1; c <= calls; ++c) {
    CallInputs ci;
    ci.extents = ext;
    if (c == 1) {
      for (const auto& [aidx, bytes] : weight_payloads) {
        ci.initial_weights.push_back(BufferUpload{aidx, bytes});
      }
    }
    for (const auto& [aidx, bytes] : input_payloads) {
      ci.caller_inputs.push_back(BufferUpload{aidx, bytes});
    }
    for (OutputSlot& os : output_slots) {
      ci.caller_outputs.push_back(BufferDownload{os.alloc_idx, os.buf});
    }

    const auto m = sess.execute(ci);
    if (!m) {
      std::cerr << "idris-ml-run: fatal: call " << c << ": "
                << formatError(m.error()) << "\n";
      return 1;
    }
    printCallMetrics("call " + std::to_string(c), *m);
  }

  for (const OutputSlot& os : output_slots) {
    std::string io_err;
    if (!writeFileBytes(os.path, os.buf, io_err)) {
      std::cerr << "idris-ml-run: fatal: " << io_err << "\n";
      return 1;
    }
  }
  return 0;
}
