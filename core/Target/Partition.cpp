// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The partition of the optimized program into the bins whose code is
// generated at once, and the linkage the bins then read; the cut of its
// parts into bins is Bins.cpp's, and taking each bin out of the program
// as a module of its own Split.cpp's. After O3 code generation is local
// to each function, so a bin holds whole components of the reference
// graph, each with the callee of its musttail calls (no tail call crosses
// an object), its comdat and an ifunc's resolver. A constant whose address
// nothing tells apart is copied into each bin that reads it. What each
// symbol names, each function calls and its size are read off the one walk
// of the module (Globals.cpp), never walked again here.

#include "idr/Target/Target.h"

#include "idr/IR/Symbols.h"
#include "idr/Analysis/Solver/Components.h"
#include "idr/Analysis/Solver/Graph.h"
#include "idr/Analysis/Solver/UnionFind.h"
#include "idr/Support/Id.h"
#include "idr/Support/Match.h"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/BitVector.h"
#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/Twine.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/GlobalAlias.h"
#include "llvm/IR/GlobalIFunc.h"
#include "llvm/IR/GlobalVariable.h"
#include "llvm/IR/Module.h"

#include <cassert>
#include <cstdint>
#include <limits>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

using namespace llvm;
using idr::target::Partition;

namespace {

// An error of the partition's, which its caller reports as the compiler's.
Error internal(const Twine &what) { return createStringError(what); }

// The nodes of the reference graph, numbered once by the partition, the
// one minter of their ids.
struct NodeMinter;
struct NodeTag {
  using Minter = NodeMinter;
};
using NodeId = idr::Id<NodeTag>;
struct NodeMinter {
  static idr::Count<NodeId> count(unsigned nodes) { return idr::Count<NodeId>(nodes); }
  static NodeId id(unsigned node) { return NodeId(node); }
};

// What a symbol of the optimized module is to the partition: declared only,
// a copied constant, one of the reference graph's nodes, which a bin
// defines, or an alias, which stands for the node of the object it aliases,
// if any. A declared role and a copied one are the homes of the same name
// (Partition::Declared, Partition::Copied).
struct Node {
  unsigned index;
};
struct Alias {
  // The symbol of the object it aliases, or none.
  std::optional<unsigned> base;
};

} // namespace

Expected<Partition> Partition::of(Module &module, const Globals &globals) {
  // The essential traversal: a linkage the walk does not record, checked
  // at the partition's boundary.
  for (GlobalVariable &variable : module.globals())
    if (variable.hasAppendingLinkage())
      return internal("the optimized module holds the appending global " + variable.getName() +
                      ", which belongs to every object and so to no one bin");
  // A symbol is its place, as the one walk of the module numbered it, and
  // every step below reads places.
  unsigned numSymbols = globals.size();
  // The objects an alias names, by place.
  BitVector aliased(numSymbols);
  // The essential traversal: an alias's object, which the walk does not record.
  for (GlobalAlias &alias : module.aliases())
    if (const GlobalObject *object = alias.getAliaseeObject())
      aliased.set(globals.placeOf(*object));

  // Roles: an available_externally body is the runtime's native half's,
  // which no bin defines, and none survives O3. Each symbol's role is
  // written once, here.
  Partition partition;
  partition.homes.resize(numSymbols);
  using SymbolRole = std::variant<Partition::Declared, Partition::Copied, Node, Alias>;
  std::vector<SymbolRole> role(numSymbols, Partition::Declared{});
  std::vector<unsigned> nodes;
  for (unsigned symbol = 0; symbol < numSymbols; ++symbol) {
    GlobalValue *value = &globals.value(symbol);
    if (value->isDeclaration() || value->hasAvailableExternallyLinkage())
      continue;
    auto node = [&]() -> SymbolRole {
      nodes.push_back(symbol);
      return Node{static_cast<unsigned>(nodes.size() - 1)};
    };
    role[symbol] = idr::target::byGlobalKind(
        *value,
        [&](GlobalAlias &alias) -> SymbolRole {
          const GlobalObject *object = alias.getAliaseeObject();
          return Alias{object ? std::optional<unsigned>(globals.placeOf(*object)) : std::nullopt};
        },
        [&](GlobalVariable &variable) -> SymbolRole {
          if (variable.isConstant() && variable.hasLocalLinkage() &&
              variable.hasAtLeastLocalUnnamedAddr() && !variable.hasComdat() &&
              !aliased.test(symbol))
            return Partition::Copied{};
          return node();
        },
        [&](const idr::OneOf<Function, GlobalIFunc> auto &) { return node(); });
  }
  // The node a symbol is, or an alias stands for; none for any other.
  auto baseOf = [&](unsigned symbol) -> std::optional<unsigned> {
    auto nodeOf = [](const SymbolRole &of) {
      return idr::match(
          of, [](Node node) -> std::optional<unsigned> { return node.index; },
          [](const idr::OneOf<Partition::Declared, Partition::Copied, Alias> auto &)
              -> std::optional<unsigned> { return std::nullopt; });
    };
    return idr::match(
        role[symbol], [](Node node) -> std::optional<unsigned> { return node.index; },
        [&](Alias alias) -> std::optional<unsigned> {
          return alias.base ? nodeOf(role[*alias.base]) : std::nullopt;
        },
        [](const idr::OneOf<Partition::Declared, Partition::Copied> auto &)
            -> std::optional<unsigned> { return std::nullopt; });
  };
  // Each symbol `from` names, a copied constant standing for what it names.
  // Each symbol enters once. A walk runs per node and per bin member, and
  // visits only what its symbol names through copies: so what it met is
  // marked with the walk's own stamp, and starting a walk clears nothing,
  // where a set the module's size, made per walk, made the walks together
  // the square of the module.
  std::vector<unsigned> metBy(numSymbols, 0);
  unsigned walk = 0;
  std::vector<unsigned> work;
  auto reach = [&](unsigned from, auto &&visit) {
    assert(walk < std::numeric_limits<unsigned>::max() && "a walk per node and per member");
    ++walk;
    work.clear();
    auto push = [&](unsigned named) {
      if (metBy[named] != walk) {
        metBy[named] = walk;
        work.push_back(named);
      }
    };
    for (unsigned named : globals.held(from).refs)
      push(named);
    while (!work.empty()) {
      unsigned named = work.back();
      work.pop_back();
      idr::match(
          role[named],
          [&](Partition::Copied) {
            for (unsigned next : globals.held(named).refs)
              push(next);
          },
          [&](const idr::OneOf<Partition::Declared, Node, Alias> auto &) { visit(named); });
    }
  };

  // Components of the reference graph, then joined.
  auto count = static_cast<unsigned>(nodes.size());
  idr::CsrBuilder<NodeTag> edges(NodeMinter::count(count));
  for (unsigned node = 0; node < count; ++node)
    reach(nodes[node], [&](unsigned named) {
      if (std::optional<unsigned> base = baseOf(named))
        edges.edge(NodeMinter::id(node), NodeMinter::id(*base));
    });
  idr::Partition<NodeTag> components = idr::components(std::move(edges).finish());
  // The forest over the nodes, dense: which root goes under the other is
  // no fact of the parts, which are numbered by their first node.
  idr::solver::UnionFind<NodeId> joined;
  joined.reserve(count);
  for (unsigned node = 0; node < count; ++node)
    (void)joined.add(NodeMinter::id(node));
  auto unite = [&](unsigned node, unsigned other) {
    idr::solver::Root<NodeId> root = joined.find(NodeMinter::id(node));
    idr::solver::Root<NodeId> child = joined.find(NodeMinter::id(other));
    if (child != root)
      joined.link(child, root);
  };
  for (auto component : components.size().ids()) {
    auto members = components.members(component);
    for (NodeId node : members)
      unite(members.front().index(), node.index());
  }
  auto join = [&](unsigned node, std::optional<unsigned> other) {
    if (other)
      unite(node, *other);
  };
  // LLVM's comdats have no number of ours, so the first node of each is
  // kept by address, for this one partition.
  DenseMap<const Comdat *, unsigned> comdatNode;
  for (unsigned node = 0; node < nodes.size(); ++node) {
    auto *object = cast<GlobalObject>(&globals.value(nodes[node]));
    if (const Comdat *comdat = object->getComdat())
      join(node, comdatNode.try_emplace(comdat, node).first->second);
    if (auto *ifunc = dyn_cast<GlobalIFunc>(object); ifunc && ifunc->getResolverFunction())
      join(node, baseOf(globals.placeOf(*ifunc->getResolverFunction())));
    // A musttail call's callee, as the walk read the function's calls.
    for (const Globals::Site &site : globals.held(nodes[node]).calls)
      if (const unsigned *callee = std::get_if<unsigned>(&site.callee);
          callee && site.call == Call::MustTail)
        join(node, baseOf(*callee));
  }

  // The parts, numbered as their first node comes in module order: a
  // part's number by its leader, which is a node.
  std::vector<Part> parts;
  std::vector<std::optional<unsigned>> partOf(nodes.size());
  for (unsigned node = 0; node < nodes.size(); ++node) {
    std::optional<unsigned> &numbered = partOf[joined.find(NodeMinter::id(node)).key().index()];
    if (!numbered) {
      numbered = static_cast<unsigned>(parts.size());
      parts.emplace_back().position = nodes[node];
    }
    Part &part = parts[*numbered];
    part.nodes.push_back(node);
    part.names.push_back(globals.value(nodes[node]).getName());
    part.size += globals.held(nodes[node]).instructions;
  }
  Expected<std::vector<Cut>> named = cut(parts);
  if (!named)
    return named.takeError();
  // Every node is in one part and every part in one bin, so each node's
  // bin is written once.
  partition.members.resize(named->size());
  std::vector<unsigned> binOfNode(nodes.size());
  for (unsigned bin = 0; bin < named->size(); ++bin) {
    partition.binList.push_back((*named)[bin].bin);
    for (unsigned index : (*named)[bin].parts)
      for (unsigned node : parts[index].nodes) {
        binOfNode[node] = bin;
        partition.members[bin].push_back(nodes[node]);
      }
  }
  // Each symbol's home, derived once from its role: a node lives in its
  // bin, an alias in its base's, with that bin's own symbols, and an alias
  // of nothing a bin defines is declared only.
  for (unsigned symbol = 0; symbol < numSymbols; ++symbol) {
    std::optional<unsigned> base = baseOf(symbol);
    partition.homes[symbol] = idr::match(
        role[symbol], [](Partition::Declared) -> Home { return Partition::Declared{}; },
        [](Partition::Copied) -> Home { return Partition::Copied{}; },
        [&](Node node) -> Home { return Partition::Defined{binOfNode[node.index]}; },
        [&](Alias) -> Home {
          if (!base)
            return Partition::Declared{};
          partition.members[binOfNode[*base]].push_back(symbol);
          return Partition::Defined{binOfNode[*base]};
        });
  }

  // The linkage every bin reads: a local symbol another bin names, directly
  // or through a copy it holds, is defined once and named across objects.
  std::vector<bool> crosses(numSymbols, false);
  for (unsigned bin = 0; bin < partition.members.size(); ++bin)
    for (unsigned symbol : partition.members[bin])
      reach(symbol, [&](unsigned other) {
        idr::match(
            partition.homes[other],
            [&](Partition::Defined home) {
              if (home.bin != bin && globals.value(other).hasLocalLinkage())
                crosses[other] = true;
            },
            [](const idr::OneOf<Partition::Declared, Partition::Copied> auto &) {});
      });
  for (unsigned symbol = 0; symbol < numSymbols; ++symbol) {
    if (!crosses[symbol])
      continue;
    GlobalValue *value = &globals.value(symbol);
    StringRef name = GlobalValue::dropLLVMManglingEscape(value->getName());
    if (name.empty())
      return internal("an unnamed symbol is read by two bins, and a symbol across objects needs a name");
    // A name of its own, reserved for a symbol two bins read: no mangled
    // name, no C name and no other reserved name is one (idr::reservedName),
    // and two distinct names give two.
    value->setName(idr::reservedName("bin", name));
    value->setLinkage(GlobalValue::ExternalLinkage);
    value->setVisibility(GlobalValue::HiddenVisibility);
    value->setDSOLocal(true);
  }
  return partition;
}
