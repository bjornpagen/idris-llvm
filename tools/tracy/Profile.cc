// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#include "../runtime-libs/Trace.h"
#include "Sources.h"
#include <tracy/TracyC.h>
#include <atomic>
#include <cstdlib>
#include <cstring>
#include <dlfcn.h>
#include <libproc.h>
#include <mutex>
#include <pthread.h>

#include <string>
#include <sys/resource.h>
#include <unistd.h>
#include <unordered_map>
#include <vector>

extern "C" void idris_sn_commit_stats(size_t*, size_t*);

namespace {
using Location = ___tracy_source_location_data;
using namespace std;
bool full;
int depth;
atomic<int64_t> live;
atomic<int64_t> allocations, releases, created, dropped;
atomic<unsigned> clients;
atomic<bool> running;
mutex lockTable;
unordered_map<pthread_mutex_t*, TracyCLockCtx>& locks() {
    static unordered_map<pthread_mutex_t*, TracyCLockCtx> entries;
    return entries;
}
TracyCLockCtx context(pthread_mutex_t* key) {
    lock_guard guard(lockTable);
    auto [it, fresh] = locks().try_emplace(key);
    if (fresh) {
        static constexpr Location loc{"Runtime mutex", "pthread_mutex_lock", "", 0, 0};
        it->second = ___tracy_announce_lockable_ctx(&loc);
    }
    return it->second;
}

// _exit may be called by a worker. Never retire Tracy under another callback.
struct Use {
    bool active;
    Use() {
        clients.fetch_add(1);
        active = running.load();
    }
    ~Use() { clients.fetch_sub(1); }
};
constexpr char cells[] = "Idris cells";
constexpr char committed[] = "snmalloc committed bytes";
constexpr char blocks[] = "snmalloc live block bytes";
constexpr char footprint[] = "Process physical footprint";
// Select by address so every lifetime has the same decision on both sides,
// even on remote frees. Reuse makes this a sample of addresses, not of time.
bool selected(const void* ptr) {
    auto key = reinterpret_cast<uintptr_t>(ptr) >> 3;
    return full || (key * UINT64_C(0x9e3779b97f4a7c15) >> 52) == 0;
}
void memory() {
    TracyCPlotI("Block allocations", allocations.load(memory_order_relaxed));
    TracyCPlotI("Block frees", releases.load(memory_order_relaxed));
    TracyCPlotI("Cell allocations", created.load(memory_order_relaxed));
    TracyCPlotI("Cell frees", dropped.load(memory_order_relaxed));
    TracyCPlotI(blocks, live.load(memory_order_relaxed));
    size_t bytes;
    idris_sn_commit_stats(&bytes, nullptr);
    TracyCPlotI(committed, bytes);
    rusage_info_v4 usage{};
    if (proc_pid_rusage(getpid(), RUSAGE_INFO_V4, reinterpret_cast<rusage_info_t*>(&usage)) == 0)
        TracyCPlotI(footprint, usage.ri_phys_footprint);
}

// Keep case blocks in their parent family for Find. The exact name and
// worker still distinguish every declaration location in the trace.
string logical(const Source* src, string_view raw) {
    if (!src) {
        if (raw.starts_with("__idris_") || raw.starts_with("__idr_") || raw.starts_with("__io_br__"))
            return string(raw.substr(0, raw.find_first_of("0123456789")));
        return string(raw);
    }
    string name(src->name);
    constexpr string_view part = "case block in ";
    for (auto at = name.find(part); at != string::npos; at = name.find(part)) name.erase(at, part.size());
    return name;
}

// Search aliases classify existing function symbols. They never open a
// region around a sequence of calls or change the program being profiled.
string_view family(string_view name) {
    if (name == "Idris.ProcessIdr.processDecls" || name == "Idris.ProcessIdr.processDecl")
        return "Typecheck declarations";
    if (name == "Idris.ProcessIdr.processMod") return "Typecheck module";
    if (name == "Idris.ProcessIdr.readModule") return "Read import";
    if (name == "Idris.Snapshot.checkSnapshot") return "Checker snapshot";
    if (name == "Idris.Snapshot.loadRoot") return "Checker freeze";
    if (name == "Front.Lower.specialize") return "Lower specialization";
    if (name == "TTImp.ProcessDecls.Totality.getTotalityErrors") return "Typecheck totality";
    if (name == "UOp.Emit.Driver.compileShards") return "LLVM driver";
    if (name == "UOp.Emit.LLVM.Module.stageLlvm" || name == "UOp.Emit.LLVM.Module.render")
        return "LLVM IR";
    if (name == "Front.Main.main" || name == "Main.main") return "Program";
    if (name.starts_with("Front.Main.")) return "Frontend";
    if (name.starts_with("UOp.Pass.Pipeline.")) return "Middle end";
    if (name.starts_with("UOp.Emit.Driver.") || name == "UOp.Emit.Stack.distribute" ||
        name == "UOp.Emit.Stack.planStack") return "Code generation";
    if (name == "UOp.Arena.openProgram" || name == "UOp.Arena.linkProgram" ||
        name == "UOp.Arena.checkModuleDeltaWith") return "Verify";
    if (name == "UOp.Emit.LLVM.Shard.partitionModule") return "Partition CGUs";
    if (name.starts_with("UOp.Pass.")) {
        // Select whole-program work, including surviving case blocks of inlined passes.
        for (auto entry : {"Defunc.liftFunctions", "Demand.discoverDemands", "Inline.runInliningWith",
                           "Inline.inlineWaveRoundST", "Inline.settleComponentsST", "Transition.pruneDispatch",
                           "Inline.Caf.memoizePureCafs", "StrWriter.lowerStringWriters", "Suspension.closeSuspensions",
                           "Rewrite.simplifyWith", "Rewrite.rewriteBodies", "StaticPromote.runStaticPromotion",
                           "Layout.computeLayoutsForImageWithRoles",
                           "Layout.Plan.buildLayoutPlan", "Perceus.allocateRowsWithNotes",
                           "ExpandReuse.checkSpecializations", "Tail.runTailPassWithNotes", "Counted.lowerCountedLoops",
                           "ExpandReuse.verifySpecializations", "FrameCycles.runFrameCyclePlanningWithStats",
                           "FrameCredits.auditFrames", "DirectResult.auditReturns", "Layout.computeUnsizedCtors"})
            if (name.substr(sizeof("UOp.Pass.") - 1) == entry) return "Middle end";
    }
    return {};
}

struct Site { const Location* loc; const char* raw; };
const Sources& declarations() {
    static const Sources sources;
    return sources;
}
Site lookup(void* pc) {
    Dl_info info{};
    const char* raw = dladdr(pc, &info) && info.dli_sname ? info.dli_sname : "[unknown]";
    auto src = declarations().find(raw);
    string name = logical(src, raw);
    // The generated C main launches a worker then calls _exit. It has no return.
    if (name == "main") return {};
    auto kind = family(name);
    if (!full && kind.empty()) return {};
    if (!kind.empty()) name = string(kind) + " / " + name;

    // Tracy reads pointers asynchronously, including after thread exit.
    static mutex guard;
    static unordered_map<string, Location> locations;
    // One Tracy source-location ID per declaration, not per specialization,
    // continuation or frame variant. Raw symbols remain in full zone text.
    if (src) name += " [" + to_string(src->line) + ":" + src->column + "]";
    lock_guard lock(guard);
    auto [it, fresh] = locations.try_emplace(std::move(name));
    if (fresh) {
        auto label = it->first.c_str();
        it->second = {label, src ? src->name : label, src ? src->file : "", src ? src->line : 0, 0};
    }
    return {&it->second, raw};
}

struct Thread {
    unordered_map<void*, Site> sites;
    vector<TracyCZoneCtx> stack;
    unsigned count = 0;
    // A synchronous supervisor can reap parallel children in any order. One
    // parent interval covers the union. Messages retain per-process boundaries.
    unsigned children = 0;
    TracyCZoneCtx wait{};

    void launched(const Location* loc, const string& text) {
        if (children++ == 0) {
            wait = depth ? ___tracy_emit_zone_begin_callstack(loc, depth, 1)
                         : ___tracy_emit_zone_begin(loc, 1);
        }
        ___tracy_emit_zone_text(wait, text.data(), text.size());
    }
    void reaped() {
        if (children && --children == 0) ___tracy_emit_zone_end(wait);
    }
    // Generated code resumes only after the supervisor returns. A lost
    // wait status must never let a tool interval outlive its caller.
    void resumed() {
        if (!children) return;
        children = 0;
        TracyCMessageLC("Child status missing at supervisor return", 0xe85d53);
        ___tracy_emit_zone_end(wait);
    }
    bool tracing() {
        if (!running.load(memory_order_relaxed)) return false;
        if (!children) return true;
        Use use;
        if (use.active) resumed();
        return use.active;
    }

    Site site(void* pc) {
        auto [it, fresh] = sites.try_emplace(pc);
        if (fresh) it->second = lookup(pc);
        return it->second;
    }
    void close() {
        auto ctx = stack.back();
        stack.pop_back();
        if (ctx.active) ___tracy_emit_zone_end(ctx);
    }
};
thread_local Thread thread;
}

extern "C" const char* idris_trace_source(const char* symbol, const char** name, uint32_t* line) {
    auto src = declarations().find(symbol);
    if (!src) return nullptr;
    *name = src->name;
    *line = src->line;
    return src->file;
}

extern "C" void idris_trace_start() {
    const char* mode = getenv("IDRIS_TRACY_CAPTURE");
    if (!mode) return;
    full = strcmp(mode, "full") == 0;
    depth = getenv("IDRIS_TRACY_DEPTH") ? atoi(getenv("IDRIS_TRACY_DEPTH")) : 12;
    if ((!full && strcmp(mode, "overview")) || depth < 0 || depth > 62) _Exit(125);
    unsetenv("IDRIS_TRACY_CAPTURE");
    mode = full ? "full" : "overview: function families, all counters, 1/4096 address sample in Memory";
    ___tracy_startup_profiler();
    for (unsigned i = 0; !TracyCIsConnected; ++i) {
        if (i == 1000) _Exit(125);
        usleep(10000);
    }
    TracyCAppInfo(mode, strlen(mode));
    TracyCMessage(mode, strlen(mode));
    TracyCPlotConfig(committed, TracyPlotFormatMemory, 1, 0, 0);
    TracyCPlotConfig(blocks, TracyPlotFormatMemory, 1, 0, 0);
    TracyCPlotConfig(footprint, TracyPlotFormatMemory, 1, 0, 0);
    memory();
    running.store(true);
}
extern "C" void idris_trace_stop() {
    if (!running.exchange(false)) return;
    while (clients.load()) sched_yield();
    thread.resumed();
    while (!thread.stack.empty()) thread.close();
    for (auto [_, ctx] : locks()) TracyCLockTerminate(ctx);
    memory();
    ___tracy_shutdown_profiler();
}

extern "C" void __cyg_profile_func_enter(void* pc, void*) {
    if (!thread.tracing()) return;
    auto [loc, raw] = thread.site(pc);
    if (!loc) { thread.stack.push_back({}); return; }
    Use use;
    if (!use.active) return;
    auto ctx = depth ? ___tracy_emit_zone_begin_callstack(loc, depth, 1)
                     : ___tracy_emit_zone_begin(loc, 1);
    if (full) ___tracy_emit_zone_text(ctx, raw, strlen(raw));
    else memory();
    thread.stack.push_back(ctx);
}
extern "C" void __cyg_profile_func_exit(void*, void*) {
    if (!thread.tracing()) return;
    if (!thread.stack.back().active) { thread.stack.pop_back(); return; }
    Use use;
    if (use.active) thread.close();
}

extern "C" void idris_trace_alloc(void* block, size_t bytes) {
    if (!running.load(memory_order_relaxed)) return;
    live.fetch_add(bytes, memory_order_relaxed);
    allocations.fetch_add(1, memory_order_relaxed);
    bool sample = selected(block);
    bool plot = ++thread.count % (full ? 4096 : 65536) == 0;
    if (!sample && !plot) return;
    Use use;
    if (!use.active) return;
    if (sample) {
        if (depth) ___tracy_emit_memory_alloc_callstack(block, bytes, depth);
        else ___tracy_emit_memory_alloc(block, bytes);
    }
    if (plot) memory();
}
extern "C" void idris_trace_free(void* block, size_t bytes) {
    if (!running.load(memory_order_relaxed)) return;
    live.fetch_sub(bytes, memory_order_relaxed);
    releases.fetch_add(1, memory_order_relaxed);
    if (!selected(block)) return;
    Use use;
    if (!use.active) return;
    if (depth) ___tracy_emit_memory_free_callstack(block, depth);
    else ___tracy_emit_memory_free(block);
}

// The default pool represents allocator blocks. Cell requests overlap
// these blocks, including on cache hits, so give them a separate pool.
extern "C" void idris_trace_cell(void* cell, size_t bytes) {
    if (!running.load(memory_order_relaxed)) return;
    created.fetch_add(1, memory_order_relaxed);
    if (!selected(cell)) return;
    Use use;
    if (!use.active) return;
    if (depth) ___tracy_emit_memory_alloc_callstack_named(cell, bytes, depth, cells);
    else ___tracy_emit_memory_alloc_named(cell, bytes, cells);
}
extern "C" void idris_trace_drop(void* cell) {
    if (!running.load(memory_order_relaxed)) return;
    dropped.fetch_add(1, memory_order_relaxed);
    if (!selected(cell)) return;
    Use use;
    if (!use.active) return;
    if (depth) ___tracy_emit_memory_free_callstack_named(cell, depth, cells);
    else ___tracy_emit_memory_free_named(cell, cells);
}

// Record process receipts without copying arguments, paths or diagnostics.
extern "C" void idris_trace_spawn(char* const* argv, int pid, int error) {
    Use use;
    if (!use.active) return;
    string_view exe(argv[0]);
    exe.remove_prefix(exe.rfind('/') + 1);
    bool llvm = exe == "opt" || exe == "llc" || exe == "clang" || exe.starts_with("llvm-");
    bool link = false;
    for (auto arg = argv; *arg; ++arg)
        link |= string_view(*arg).starts_with("--ld-path=") || strcmp(*arg, "-fuse-ld=mold") == 0;
    string text = (error ? "Spawn failed " : link ? "LLVM link " : llvm ? "LLVM tool " : "Process ") +
                  string(exe) + (error ? " errno=" + to_string(error) : " pid=" + to_string(pid));
    if (!error) {
        static constexpr Location linker{"Linker wait / LLVM link", "posix_spawnp", "", 0, 0xf1ab54};
        static constexpr Location tools{"LLVM tool wait", "posix_spawnp", "", 0, 0x55a6c8};
        static constexpr Location process{"Child process wait", "posix_spawnp", "", 0, 0x638093};
        thread.launched(link ? &linker : llvm ? &tools : &process, text);
    }
    TracyCMessage(text.data(), text.size());
    memory();
}
extern "C" void idris_trace_status(int pid, int status) {
    Use use;
    if (!use.active) return;
    string text = "Child pid=" + to_string(pid) + " status=" + to_string(status);
    TracyCMessageC(text.data(), text.size(), status ? 0xe85d53 : 0x5cab85);
    thread.reaped();
}

// Only the runtime calls these adapters. Never hold a profiler reference
// across a blocking OS call, since the process can exit on another thread.
extern "C" int idris_trace_mutex_lock(pthread_mutex_t* key) {
    {
        Use use;
        if (use.active) TracyCLockBeforeLock(context(key));
    }
    int status = pthread_mutex_lock(key);
    Use use;
    if (use.active && !status) TracyCLockAfterLock(context(key));
    return status;
}
extern "C" int idris_trace_mutex_unlock(pthread_mutex_t* key) {
    Use use;
    if (use.active) TracyCLockBeforeUnlock(context(key));
    return pthread_mutex_unlock(key);
}
extern "C" int idris_trace_cond_wait(pthread_cond_t* cond, pthread_mutex_t* key) {
    // The OS releases and reacquires inside cond_wait. The sleep interval
    // gives no independent measurement of time spent acquiring the mutex.
    {
        Use use;
        if (use.active) TracyCLockBeforeUnlock(context(key));
    }
    int status = pthread_cond_wait(cond, key);
    Use use;
    if (use.active && !status) TracyCLockAfterTryLock(context(key), true);
    return status;
}
extern "C" int idris_trace_mutex_destroy(pthread_mutex_t* key) {
    int status = pthread_mutex_destroy(key);
    Use use;
    if (use.active && !status) {
        lock_guard guard(lockTable);
        if (auto node = locks().extract(key)) TracyCLockTerminate(node.mapped());
    }
    return status;
}
