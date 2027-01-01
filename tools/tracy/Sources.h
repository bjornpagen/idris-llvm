// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#pragma once
#include <cstdlib>
#include <cstring>
#include <string>
#include <string_view>
#include <unordered_map>
#include <sys/stat.h>

// Only traced executables link this client and its immutable declaration table.
extern "C" const char idris_trace_map[];

namespace {
struct Source {
    const char* name;
    const char* file;
    unsigned line;
    const char* column;
};

// A TTC has a module path without its package. Accept only a unique match
// within a source tree, preferring staged inputs. Tracy opens relative paths
// in the recorder's working directory, which can contain unrelated files.
std::string filePath(std::string_view path) {
    if (path.starts_with('/')) return std::string(path);
    if (!path.ends_with(".idr") || path.starts_with("../") || path.find("/../") != path.npos) return {};
    const char* prefix = getenv("IDRIS2_PREFIX");
    const char* root = getenv("IDRIS_LLVM_ROOT");
    struct Package { const char* staged; const char* checkout; };
    static constexpr Package packages[] = {
        {"idris-llvm-checker/src", "compiler/checker/src"},
        {"idris-llvm-foundation/kernel", "compiler/uop/kernel"},
        {"idris-llvm-pipeline/pipeline", "compiler/uop/pipeline"},
        {"idris-llvm-emit/emit", "compiler/uop/emit"},
        {"typecomb/src", "third_party/typecomb/idris/src"},
        {"base", ".toolchain/idris2/src/libs/base"},
        {"prelude", ".toolchain/idris2/src/libs/prelude"},
        {"idris-linear", "libs/idris-linear"},
        {"idris-array", "libs/idris-array"},
        {"idris-concurrency", "libs/idris-concurrency"},
        {"idris-hash", "libs/idris-hash"},
        {"idris-contrib", "libs/idris-contrib"},
        {"idris-json", "libs/idris-json"},
        {"idris-ml", "libs/idris-ml"},
        {"idris-ml-cpu", "libs/idris-ml-cpu"},
    };
    for (bool staged : {true, false}) {
        const auto base = staged ? prefix : root;
        if (!base || *base != '/') continue;
        std::string dir = base;
        dir.erase(dir.find_last_not_of('/') + 1);
        if (staged) dir = dir.substr(0, dir.rfind('/')) + "/packages";
        std::string match;
        for (auto pkg : packages) {
            auto file = dir + "/" + (staged ? pkg.staged : pkg.checkout) + "/" + std::string(path);
            struct stat st;
            if (stat(file.c_str(), &st) || !S_ISREG(st.st_mode)) continue;
            if (!match.empty()) return {};
            match.swap(file);
        }
        if (!match.empty()) return match;
    }
    return {};
}

struct Sources {
    std::unordered_map<std::string_view, std::string> files;
    std::unordered_map<std::string_view, Source> workers;

    Sources() {
        auto row = idris_trace_map;
        auto field = [&]() {
            auto s = row;
            row += strlen(s) + 1;
            return s;
        };
        while (*row) {
            auto worker = field();
            auto name = field();
            auto file = field();
            auto [it, added] = files.try_emplace(file);
            if (added) it->second = filePath(file);
            auto line = static_cast<unsigned>(strtoul(field(), nullptr, 10));
            workers.emplace(worker, Source{name, it->second.c_str(), line, field()});
        }
        // Specializations come before the continuations that can refer to
        // them. Resolve their parents exactly as we resolve native frames.
        ++row;
        while (*row) {
            auto alias = field();
            if (auto source = find(field())) workers.emplace(alias, *source);
        }
    }

    const Source* find(std::string_view symbol) const {
        // All frame variants of one specialization point at the declaration.
        // Match the complete mangled worker, including its unique function ID.
        constexpr std::string_view trmc = "__trmc_";
        if (symbol.starts_with(trmc)) symbol.remove_prefix(trmc.size());
        symbol = symbol.substr(0, symbol.find('.'));
        for (std::string_view role : {"__fast", "__fr", "__slow", "__sw"}) {
            if (symbol.ends_with(role)) symbol.remove_suffix(role.size());
        }
        // A lifted lambda records its enclosing declaration against the
        // collector's ordinal. The remaining component is the local node.
        if (symbol.starts_with("__idris_lam_")) symbol = symbol.substr(0, symbol.rfind('_'));
        auto it = workers.find(symbol);
        return it == workers.end() ? nullptr : &it->second;
    }
};
}
