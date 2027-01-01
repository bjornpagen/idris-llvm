// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#pragma once
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>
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

// Package staging records the declared source roots relative to the
// snapshot. A relative module without one unique file stays unresolved.
std::vector<std::string> packageRoots() {
    std::vector<std::string> roots;
    const char* prefix = getenv("IDRIS2_PREFIX");
    if (!prefix || *prefix != '/') return roots;
    std::string dir = prefix;
    dir.erase(dir.find_last_not_of('/') + 1);
    dir = dir.substr(0, dir.rfind('/')) + "/packages/";
    std::ifstream input(dir + "source-roots");
    for (std::string root; std::getline(input, root);) {
        if (root.empty() || root.front() == '/' || ("/" + root + "/").find("/../") != root.npos) return {};
        roots.push_back(dir + root + "/");
    }
    return roots;
}

std::string filePath(std::string_view path, const std::vector<std::string>& roots) {
    if (path.starts_with('/')) return std::string(path);
    if (!path.ends_with(".idr") || path.starts_with("../") || path.find("/../") != path.npos) return {};
    std::string match;
    for (const auto& root : roots) {
        auto file = root + std::string(path);
        struct stat st;
        if (stat(file.c_str(), &st) || !S_ISREG(st.st_mode)) continue;
        if (!match.empty()) return {};
        match.swap(file);
    }
    return match;
}

struct Sources {
    std::unordered_map<std::string_view, std::string> files;
    std::unordered_map<std::string_view, Source> workers;

    Sources() {
        const auto roots = packageRoots();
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
            if (added) it->second = filePath(file, roots);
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
