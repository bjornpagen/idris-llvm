// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#include "MetalSession.h"
#include "Plan.h"
#include "ArrayPlan.h"
#include <charconv>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

using namespace idris::ml;

double toMiB(uint64_t bytes) {
  return static_cast<double>(bytes) / (1024.0 * 1024.0);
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

bool readFileBytes(const std::filesystem::path& path, uint64_t expected,
                   std::vector<uint8_t>& out, std::string& err) {
  std::ifstream ifs(path, std::ios::binary | std::ios::ate);
  if (!ifs) {
    err = "cannot open file: " + path.string();
    return false;
  }
  const std::streamoff sz = ifs.tellg();
  if (sz < 0 || static_cast<uint64_t>(sz) != expected) {
    err = "expected a " + std::to_string(expected) + "-byte payload at " + path.string();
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
  ofs.close();
  if (!ofs) {
    err = "failed closing output file: " + path.string();
    return false;
  }
  return true;
}

void printUsage(const char* prog) {
  std::cerr
      << "Usage:\n"
      << "  " << prog << " --array <plan.json> --output SLOT=FILE [--output SLOT=FILE]... [--calls N] [--prepare]\n"
      << "  " << prog
      << " --plan <plan.tsv> [--extent NAME=VAL]... [--weight ID=FILE]...\n"
      << "     [--input ID=FILE]... [--output ID=FILE]... [--calls N] [--prepare]\n"
      << "  " << prog << " --device-info\n"
      << "  " << prog << " --inspect-safetensors <shard.safetensors> <tensor_name>\n";
}

int run(int argc, char** argv) {
  if (argc < 2) {
    printUsage(argv[0]);
    return 2;
  }

  std::optional<std::filesystem::path> plan_path;
  std::optional<std::filesystem::path> array_path;
  std::vector<std::pair<std::string, int64_t>> cli_extents;
  std::vector<std::pair<std::string, std::filesystem::path>> cli_inputs;
  std::vector<std::pair<std::string, std::filesystem::path>> cli_weights;
  std::vector<std::pair<std::string, std::filesystem::path>> cli_outputs;
  int calls = 1;
  bool do_prepare = false;
  bool device_info_only = false;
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
    if (arg == "--array" && !array_path && i + 1 < argc) {
      array_path = std::filesystem::path(argv[++i]);
    } else if (arg == "--plan" && !plan_path && i + 1 < argc) {
      plan_path = std::filesystem::path(argv[++i]);
    } else if (arg == "--extent" && i + 1 < argc) {
      const auto kv = splitEq(argv[++i]);
      if (!kv) {
        std::cerr << "idris-ml-run: invalid --extent, expected NAME=VAL\n";
        return 2;
      }
      int64_t v = 0;
      const auto value = kv->second;
      const auto [end, ec] = std::from_chars(value.data(), value.data() + value.size(), v);
      if (ec != std::errc{} || end != value.data() + value.size()) {
        std::cerr << "idris-ml-run: invalid integer in --extent\n";
        return 2;
      }
      cli_extents.emplace_back(std::string(kv->first), v);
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
      const std::string_view count(argv[++i]);
      const auto [end, ec] = std::from_chars(count.data(), count.data() + count.size(), calls);
      if (ec != std::errc{} || end != count.data() + count.size() || calls < 1) {
        std::cerr << "idris-ml-run: --calls must be >= 1\n";
        return 2;
      }
    } else if (arg == "--prepare") {
      do_prepare = true;
    } else if (arg == "--device-info") {
      device_info_only = true;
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

  if (array_path && (plan_path || inspect_st || device_info_only || !cli_extents.empty() ||
                     !cli_weights.empty() || !cli_inputs.empty() || cli_outputs.empty())) {
    std::cerr << "idris-ml-run: --array binds its inputs and extents and requires --output SLOT=FILE\n";
    return 2;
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

  if (!plan_path && !array_path) {
    std::cerr << "idris-ml-run: missing --array or --plan\n";
    printUsage(argv[0]);
    return 2;
  }

  auto vp = array_path ? array::read(*array_path) : parseExecutionPlanFile(*plan_path);
  if (!vp) {
    std::cerr << "idris-ml-run: fatal: " << formatError(vp.error()) << "\n";
    return 1;
  }
  struct OutputSlot {
    AllocIdx alloc_idx;
    std::filesystem::path path;
    std::vector<uint8_t> buf;
  };
  std::vector<OutputSlot> output_slots;
  for (const auto& [name, file] : cli_outputs) {
    const auto idx = vp->findAlloc(name);
    if (!idx || vp->allocations()[*idx].role != BufferRole::CallerOutput ||
        (array_path && std::ranges::any_of(output_slots, [&](const OutputSlot& s) {
          return s.alloc_idx == *idx || s.path.lexically_normal() == file.lexically_normal();
        }))) {
      std::cerr << "idris-ml-run: invalid or duplicate --output " << name << "\n";
      return 1;
    }
    output_slots.push_back({*idx, file, {}});
  }
  const auto publish = [&]() {
    for (const OutputSlot& os : output_slots) {
      std::string error;
      if (!writeFileBytes(os.path, os.buf, error)) {
        std::cerr << "idris-ml-run: " << error << "\n";
        return 1;
      }
    }
    return 0;
  };
  if (array_path) {
    // An empty artifact only publishes the manifest. No buffers, shader
    // or device are needed to deliver its zero-length results.
    if (vp->kernels().empty()) {
      std::cout << "empty result, no GPU submission\n";
      return publish();
    }
    for (const auto& alloc : vp->allocations()) {
      if (alloc.role == BufferRole::CallerOutput) continue;
      auto& files = alloc.role == BufferRole::ReadOnlyWeight ? cli_weights : cli_inputs;
      files.emplace_back(alloc.id, array_path->parent_path() / (alloc.id + ".bin"));
    }
  }
  auto sess_res = MetalSession::create(std::move(*vp));
  if (!sess_res) {
    std::cerr << "idris-ml-run: fatal: " << formatError(sess_res.error())
              << "\n";
    return 1;
  }
  MetalSession sess = std::move(*sess_res);
  printDeviceInfo(sess.deviceInfo());

  ExtentValues ext = ExtentValues::forPlan(sess.plan());
  for (const auto& [k, v] : cli_extents) {
    if (!ext.setByName(sess.plan(), k, v)) {
      std::cerr << "idris-ml-run: fatal: unknown extent '" << k
                << "' for plan '" << sess.plan().name() << "'\n";
      return 1;
    }
  }

  // Validate all host payloads before uploading any immutable weight.
  // A missing file must never silently turn into a tensor of zeros.
  const auto& slots = sess.plan().allocations();
  std::vector<std::optional<std::vector<uint8_t>>> uploads(slots.size());
  const auto load = [&](const auto& files, BufferRole role) {
    for (const auto& [id, path] : files) {
      const auto idx = sess.plan().findAlloc(id);
      if (!idx || slots[*idx].role != role || uploads[*idx] ||
          !std::holds_alternative<CallerSupplied>(slots[*idx].backing)) {
        std::cerr << "idris-ml-run: unexpected or duplicate payload '" << id << "'\n";
        return false;
      }
      auto& bytes = uploads[*idx].emplace();
      std::string error;
      if (!readFileBytes(path, slots[*idx].byte_size, bytes, error)) {
        std::cerr << "idris-ml-run: " << error << "\n";
        return false;
      }
    }
    return true;
  };
  if (!load(cli_weights, BufferRole::ReadOnlyWeight) ||
      !load(cli_inputs, BufferRole::CallerInput)) return 1;
  CallInputs ci;
  ci.extents = std::move(ext);
  for (AllocIdx idx = 0; idx < slots.size(); ++idx) {
    const AllocSpec& a = slots[idx];
    if (!std::holds_alternative<CallerSupplied>(a.backing)) continue;
    if (a.role != BufferRole::CallerInput && a.role != BufferRole::ReadOnlyWeight) continue;
    if (a.byte_size == 0 && !uploads[idx]) continue;
    if (!uploads[idx]) {
      std::cerr << "idris-ml-run: expected one " << a.byte_size
                << "-byte payload for '" << a.id << "'\n";
      return 1;
    }
    if (array_path && !array::validIndices(sess.plan(), idx, *uploads[idx])) {
      std::cerr << "idris-ml-run: invalid indirect indices in backing " << a.id << "\n";
      return 1;
    }
    auto& dest = a.role == BufferRole::CallerInput ? ci.caller_inputs : ci.initial_weights;
    dest.push_back(BufferUpload{idx, *uploads[idx]});
  }

  if (do_prepare) {
    const auto pm = sess.prepare();
    if (!pm) {
      std::cerr << "idris-ml-run: fatal: " << formatError(pm.error()) << "\n";
      return 1;
    }
    printCallMetrics("prepare", *pm);
  }

  for (OutputSlot& os : output_slots) {
    os.buf.resize(slots[os.alloc_idx].byte_size);
    ci.caller_outputs.push_back(BufferDownload{os.alloc_idx, os.buf});
  }
  for (int c = 0; c < calls; ++c) {
    const auto m = sess.execute(ci);
    if (!m) {
      std::cerr << "idris-ml-run: fatal: call " << (c + 1) << ": "
                << formatError(m.error()) << "\n";
      return 1;
    }
    printCallMetrics("call " + std::to_string(c + 1), *m);
    ci.initial_weights.clear();
  }

  return publish();
}

}  // namespace

extern "C" int idris_ml_run(int argc, char** argv) {
  @autoreleasepool {
    return run(argc, argv);
  }
}
