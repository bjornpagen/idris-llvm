// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Single-source op metadata table and iterative Tarjan SCC helper.

#include "UOp/Meta.h"

#include <algorithm>
#include <array>

namespace idr {

namespace {

enum OpBit : uint8_t { kWr = 1u << 0, kGp = 1u << 1 };
struct OpInfo { std::string_view name; OpRole role; ArgTag arg; Phase minP, maxP; uint8_t bits; };

constexpr Phase P0 = Phase::PreDefunc, P1 = Phase::PostDefunc, P4 = Phase::PostMemory, P5 = Phase::PostFrames;
constexpr OpRole rP = OpRole::RolePure, rA = OpRole::RoleParam, rS = OpRole::RoleStmt, rT = OpRole::RoleTerm;

constexpr std::array<OpInfo, kNumOps> kOpTable = {{
    {"const", rP, ArgTag::Const, P0, P5, kGp},               {"param", rA, ArgTag::ParamSlot, P0, P5, kGp},
    {"alu", rP, ArgTag::Alu, P0, P5, kGp},                   {"cast", rP, ArgTag::Cast, P0, P5, kGp},
    {"where", rP, ArgTag::None, P0, P5, kGp},                {"join", rS, ArgTag::Region, P0, P5, kGp},
    {"loop", rS, ArgTag::Region, P0, P5, kGp},               {"jump", rT, ArgTag::Jump, P0, P5, kGp},
    {"switch", rT, ArgTag::Switch, P0, P5, kGp},             {"return", rT, ArgTag::None, P0, P5, kGp},
    {"call", rS, ArgTag::Call, P0, P5, kWr},                 {"tail_call", rT, ArgTag::Call, P0, P5, kWr},
    {"guard", rS, ArgTag::Guard, P0, P5, 0u},                {"crash", rT, ArgTag::Crash, P0, P5, 0u},
    {"unreachable", rT, ArgTag::Unreachable, P0, P5, kGp},   {"wait", rT, ArgTag::Wait, P0, P5, 0u},
    {"con", rS, ArgTag::Con, P0, P5, 0u},                    {"field", rP, ArgTag::Field, P0, P5, 0u},
    {"tag", rP, ArgTag::None, P0, P5, 0u},                   {"lambda", rS, ArgTag::Lambda, P0, P0, 0u},
    {"apply", rS, ArgTag::None, P0, P0, 0u},                 {"memo_delay", rS, ArgTag::MemoDelay, P0, P5, 0u},
    {"memo_force", rS, ArgTag::MemoForce, P0, P5, kWr},      {"array_build", rS, ArgTag::ArrayBuild, P0, P1, 0u},
    {"array_index", rP, ArgTag::None, P0, P5, kGp},          {"array_view", rP, ArgTag::ArrayView, P0, P5, kGp},
    {"range", rS, ArgTag::Range, P0, P5, kGp},               {"reduce", rS, ArgTag::Reduce, P0, P5, kGp},
    {"barrier", rS, ArgTag::None, P0, P5, kGp},              {"alloc", rS, ArgTag::Alloc, P0, P5, kGp},
    {"load", rS, ArgTag::Load, P0, P5, kGp},                 {"store", rS, ArgTag::Store, P0, P5, kWr | kGp},
    {"exchange", rS, ArgTag::None, P0, P5, kWr},             {"swap", rS, ArgTag::None, P0, P5, kWr},
    {"array_update", rS, ArgTag::ArrayUpdate, P0, P5, kWr},  {"str_concat", rS, ArgTag::None, P0, P5, 0u},
    {"str_write", rS, ArgTag::None, P0, P5, kWr},            {"dup", rS, ArgTag::None, P4, P5, kWr},
    {"drop", rS, ArgTag::Drop, P4, P5, kWr},                 {"is_unique", rS, ArgTag::None, P4, P5, 0u},
    {"reset", rS, ArgTag::None, P4, P5, kWr},                {"reuse", rS, ArgTag::Reuse, P4, P5, kWr},
    {"hole", rS, ArgTag::Hole, P0, P5, kWr},                 {"frame_op", rS, ArgTag::Frame, P5, P5, kWr},
    {"ext_call", rS, ArgTag::ExtSym, P0, P5, kWr},
}};

bool opBit(Op op, uint8_t b) {
  const auto i = static_cast<size_t>(op);
  return i < kOpTable.size() && (kOpTable[i].bits & b) != 0u;
}

} // namespace

std::string_view opName(Op op) { const auto i = static_cast<size_t>(op); return i < kOpTable.size() ? kOpTable[i].name : "invalid"; }
OpRole opRole(Op op) { const auto i = static_cast<size_t>(op); return i < kOpTable.size() ? kOpTable[i].role : OpRole::RoleStmt; }
ArgTag opExpectedArg(Op op) { const auto i = static_cast<size_t>(op); return i < kOpTable.size() ? kOpTable[i].arg : ArgTag::None; }
bool opWritesMemory(Op op) { return opBit(op, kWr); }
bool gpuOpAllowed(Op op) { return opBit(op, kGp); }

bool allowedInPhase(Phase ph, Op op) {
  const auto i = static_cast<size_t>(op);
  return i < kOpTable.size() && static_cast<uint8_t>(kOpTable[i].minP) <= static_cast<uint8_t>(ph) &&
         static_cast<uint8_t>(ph) <= static_cast<uint8_t>(kOpTable[i].maxP);
}

std::vector<std::vector<uint32_t>> computeTarjanSccs(const std::vector<std::vector<uint32_t>> &adj) {
  const size_t n = adj.size();
  std::vector<uint32_t> disc(n, 0u), low(n, 0u), st;
  std::vector<uint8_t> onSt(n, 0u);
  std::vector<std::vector<uint32_t>> sccs;
  std::vector<std::pair<uint32_t, size_t>> dfs;
  uint32_t timer = 0u;
  for (uint32_t root = 0u; root < n; ++root) {
    if (disc[root] != 0u) continue;
    disc[root] = low[root] = ++timer; st.push_back(root); onSt[root] = 1u; dfs.push_back({root, 0u});
    while (!dfs.empty()) {
      auto &[u, ei] = dfs.back();
      if (ei < adj[u].size()) {
        const uint32_t v = adj[u][ei++];
        if (disc[v] == 0u) { disc[v] = low[v] = ++timer; st.push_back(v); onSt[v] = 1u; dfs.push_back({v, 0u}); }
        else if (onSt[v]) low[u] = std::min(low[u], disc[v]);
      } else {
        const uint32_t doneU = u; dfs.pop_back();
        if (!dfs.empty()) low[dfs.back().first] = std::min(low[dfs.back().first], low[doneU]);
        if (low[doneU] == disc[doneU]) {
          std::vector<uint32_t> comp;
          for (;;) { const uint32_t w = st.back(); st.pop_back(); onSt[w] = 0u; comp.push_back(w); if (w == doneU) break; }
          sccs.push_back(std::move(comp));
        }
      }
    }
  }
  return sccs;
}

} // namespace idr
