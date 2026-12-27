// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#include "../../packages/device-hosts/Ml/MetalSession.h"
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <spawn.h>
#include <sys/wait.h>
#include <unistd.h>
#include <unordered_set>

using namespace idris::ml;
extern char **environ;

// The assembler gets anonymous files. A pathname cannot replace the checked
// input between diagnostics and compilation or retain an image after the gate.
static bool run(FILE* src, FILE* image, std::initializer_list<const char*> args) {
  std::vector<char*> argv;
  for (auto arg : args) argv.push_back(const_cast<char*>(arg));
  argv.push_back(nullptr);
  posix_spawn_file_actions_t actions;
  if (posix_spawn_file_actions_init(&actions)) return false;
  pid_t pid;
  bool started = lseek(fileno(src), 0, SEEK_SET) == 0 &&
      !posix_spawn_file_actions_adddup2(&actions, fileno(src), STDIN_FILENO) &&
      (!image || !posix_spawn_file_actions_adddup2(&actions, fileno(image), STDOUT_FILENO)) &&
      !posix_spawnp(&pid, argv.front(), &actions, nullptr, argv.data(), environ);
  posix_spawn_file_actions_destroy(&actions);
  int status;
  return started && waitpid(pid, &status, 0) == pid && WIFEXITED(status) && !WEXITSTATUS(status);
}

static bool offline(const ValidatedPlan& plan) {
  const char* arch = nullptr;
  switch (plan.profile()) {
    case Profile::Sm86: arch = "sm_86"; break;
    case Profile::Sm100a: arch = "sm_100a"; break;
    case Profile::Sm103a: arch = "sm_103a"; break;
    case Profile::M2Max: case Profile::Apple10: case Profile::Apple11: break;
  }
  std::unordered_set<KernelIdx> seen;
  for (const auto& kernel : plan.kernels()) {
    if (!seen.insert(kernel.program).second) continue;
    const auto& program = plan.program(kernel);
    const auto& code = program.source;
    using File = std::unique_ptr<FILE, decltype(&fclose)>;
    File src(tmpfile(), fclose), image(tmpfile(), fclose);
    if (!src || !image || fwrite(code.data(), 1, code.size(), src.get()) != code.size() ||
        fflush(src.get())) return false;
    if (arch && seen.size() == 1) {
      File banner(tmpfile(), fclose);
      char line[256];
      if (!banner || !run(src.get(), banner.get(), {"ptxas", "--version"}) ||
          fseek(banner.get(), 0, SEEK_SET) || !fgets(line, sizeof line, banner.get()) || !strstr(line, "ptxas"))
        return false;
    }
    if (arch) {
      const auto* lint = getenv("IDRIS_LLVM_TOOL");
      if (!lint || !run(src.get(), nullptr, {lint, "ptx-diagnostics", arch, program.entry.c_str()}) ||
          !run(src.get(), image.get(), {"ptxas", "-arch", arch, "-v", "--fmad=false",
              "--warn-on-spills", "--warning-as-error", "-o", "/dev/fd/1", "/dev/fd/0"})) return false;
    } else {
      if (seen.size() == 1 && !run(src.get(), nullptr, {"xcrun", "--sdk", "macosx", "metal", "--version"}))
        return false;
      if (!run(src.get(), image.get(), {"xcrun", "--sdk", "macosx", "metal", "-x", "metal",
              "-std=metal4.0", "-fno-fast-math", "-Werror", "-c", "-", "-o", "-"})) return false;
    }
    char magic[4];
    if (fseek(image.get(), 0, SEEK_END) || ftell(image.get()) <= 64 || fseek(image.get(), 0, SEEK_SET) ||
        fread(magic, 1, 4, image.get()) != 4 ||
        memcmp(magic, arch ? "\177ELF" : "\336\300\027\013", 4)) return false;
    printf("%s assembled for %s\n", program.entry.c_str(), arch ? arch : "Metal");
  }
  return !seen.empty();
}

static int fail(const std::string& msg) {
  fprintf(stderr, "%s\n", msg.c_str());
  return 1;
}

int main(int argc, char** argv) {
  if (argc != 3) return 2;
  auto checked = readPlan(argv[1], argv[2]);
  if (!checked) return fail(formatError(checked.error()));
  if (checked->kernels().empty()) return fail("No kernels to inspect");
  if (productFor(checked->profile())->language != 1)
    return offline(*checked) ? 0 : fail("PTX diagnostics, assembly or ELF check failed");
#ifdef __APPLE__
  for (const auto& k : checked->kernels()) {
    const auto& code = checked->program(k).source;
    if (checked->profile() == Profile::M2Max && (code.contains("metal_tensor") || code.contains("mpp::")))
      return fail("M2 cannot authorize cooperative tensors");
  }
  auto session = MetalSession::create(std::move(*checked));
  if (!session) return fail(formatError(session.error()));
  auto ready = session->prepare();
  if (!ready) return fail(formatError(ready.error()));
  const auto limit = session->deviceInfo().max_threadgroup_memory_length;
  puts("Metal kernel SIMD max_threads static_bytes device_limit");
  for (KernelIdx i = 0; i < session->plan().kernels().size(); ++i) {
    auto p = session->pipelineInfo(i);
    if (!p) return fail("Missing Metal pipeline");
    printf("%s %u %u %llu %llu\n", p->kernel_id.c_str(), p->thread_execution_width,
           p->max_total_threads_per_threadgroup, p->static_threadgroup_memory_length, limit);
    if (!p->compiler_warnings.empty()) return fail(p->compiler_warnings);
    if (p->thread_execution_width != 32 || p->max_total_threads_per_threadgroup < 256 ||
        p->static_threadgroup_memory_length > 32768 || p->static_threadgroup_memory_length > limit)
      return fail("Expected SIMD 32, at least 256 threads and at most 32 KiB static threadgroup memory");
  }
  return offline(session->plan()) ? 0 : fail("Metal offline compilation or AIR check failed");
#else
  return fail("Metal inspection requires macOS");
#endif
}
