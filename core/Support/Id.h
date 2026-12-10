// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Dense ids, and the arrays and sets they index: the coordinates of every
// fact a solver or a pass keeps per thing. A thing numbered once is found
// by its id in one load, so no fact about it lives in a map keyed by a
// pointer, a value or a name, and no lookup by its id can miss.
//
// An id names the set `Tag` stands for, and only `Tag::Minter`, the code
// that numbered the set, can make one or say how many it made. So an id in
// hand was minted by its owner, an array sized by a Count is exactly as
// long as the set, and an id of one set cannot index another set's array:
// the tags differ, so the call does not compile. Indexing by a raw integer
// is deleted, with the reason in the message.
//
// Nothing here names MLIR. A numbering of IR handles mints these ids where
// the IR is read; what is solved over them is solved over dense integers.
// Each array and set takes its memory through the footprint's allocator,
// so the most a run held of them is its footprint.
#ifndef IDR_SUPPORT_ID_H
#define IDR_SUPPORT_ID_H

#include "idr/Support/Changed.h"
#include "idr/Support/Footprint.h"

#include <cassert>
#include <compare>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <limits>
#include <ranges>
#include <span>
#include <type_traits>
#include <utility>

namespace idr {

template <class IdT>
class Count;

// A dense id of the set `Tag` names, numbered from 0 by `Tag::Minter`. It
// has no default: an id always names something its minter numbered.
template <class Tag, std::unsigned_integral Rep = std::uint32_t>
class Id {
public:
  using tag = Tag;
  using rep = Rep;

  // The id's number, for the arrays it indexes and for LLVM's numbered
  // graph algorithms; never a key of a hashed container.
  constexpr Rep index() const { return raw; }

  friend constexpr auto operator<=>(Id, Id) = default;

private:
  constexpr explicit Id(Rep at) : raw(at) {}

  friend typename Tag::Minter;
  template <class>
  friend class Count;
  // A compressed row stores the ids its builder was given as their numbers
  // and hands them back typed (the solver layer's graphs): wrapping a stored
  // number mints nothing new.
  template <class>
  friend class IdRange;

  Rep raw;
};

// How many ids a minter made: the only size an IndexVector, a BitSet or a
// Ragged takes, and the one way to visit every id.
template <class IdT>
class Count {
public:
  using rep = typename IdT::rep;

  constexpr rep value() const { return n; }

  // Every id, in order.
  constexpr auto ids() const {
    return std::views::iota(rep{0}, n) | std::views::transform([](rep at) { return IdT(at); });
  }

  friend constexpr bool operator==(Count, Count) = default;

private:
  constexpr explicit Count(rep made) : n(made) {}

  friend typename IdT::tag::Minter;

  rep n;
};

// A fact per id. Indexing is libc++'s checked operator[], kept on purpose:
// the bound is not in the type, since two scopes numbered under one tag
// (two functions' values) share the type and differ in count, so an id of
// one could reach the other's array. That bound is a fact not known until
// the compiler runs, and its check is libc++'s hardening, nothing of ours.
template <class IdT, class T>
class IndexVector {
  static_assert(!std::same_as<T, bool>, "a set of ids is a BitSet");

public:
  explicit IndexVector(Count<IdT> n)
    requires std::default_initializable<T>
      : count(n), items(n.value()) {}

  IndexVector(Count<IdT> n, const T &init) : count(n), items(n.value(), init) {}

  // Each id's fact made from the id: the form for a type with no default,
  // an id of another set among them, which has no meaningful one.
  template <class Tabulate>
    requires std::invocable<Tabulate &, IdT> &&
             std::convertible_to<std::invoke_result_t<Tabulate &, IdT>, T> &&
             (!std::convertible_to<Tabulate, T>)
  IndexVector(Count<IdT> n, Tabulate tabulate) : count(n) {
    items.reserve(n.value());
    for (IdT id : n.ids())
      items.push_back(std::invoke(tabulate, id));
  }

  Count<IdT> size() const { return count; }

  T &operator[](IdT id) [[clang::lifetimebound]] { return items[id.index()]; }
  const T &operator[](IdT id) const [[clang::lifetimebound]] { return items[id.index()]; }
  template <std::integral I>
  T &operator[](I) = delete("index by the id its minter made");
  template <std::integral I>
  const T &operator[](I) const = delete("index by the id its minter made");

  friend bool operator==(const IndexVector &, const IndexVector &) = default;

private:
  Count<IdT> count;
  footprint::Vector<T> items;
};

// A fact per id of a set another minter grows (a Numbering that numbers
// values as a walk makes them): the row of each id appended as the id is
// minted, in the order minted, so the column is never shorter than the set
// it is read for; indexed by the id, and it mints none.
template <class IdT, class T>
class Column {
public:
  void reserve(std::size_t rows) { items.reserve(rows); }
  void append(IdT id, T row) {
    assert(id.index() == items.size() && "a row per id, in the order its minter numbered it");
    items.push_back(std::move(row));
  }
  T &operator[](IdT id) [[clang::lifetimebound]] { return items[id.index()]; }
  const T &operator[](IdT id) const [[clang::lifetimebound]] { return items[id.index()]; }

private:
  footprint::Vector<T> items;
};

// A fact per id of a set that grows while it is solved: each push mints the
// next id with its row, so an id is only ever made together with the fact
// it indexes, and the table is the tag's minter (`Tag::Minter` names it).
// Every fact kept per such id is a field of `T`, so one push grows them
// all and no side array can be shorter than the set. Rows move as the
// table grows, so a push takes its row by value and a reference into a row
// is not held across one.
template <class IdT, class T>
class Table {
  using rep = typename IdT::rep;

public:
  Table() = default;

  void reserve(std::size_t rows) { items.reserve(rows); }

  // `row`'s id, the next.
  [[nodiscard("a row is reached by the id its push mints")]] IdT push(T row) {
    auto at = static_cast<rep>(items.size());
    items.push_back(std::move(row));
    return IdT(at);
  }

  template <class... Args>
    requires std::constructible_from<T, Args...>
  [[nodiscard("a row is reached by the id its push mints")]] IdT emplace(Args &&...args) {
    auto at = static_cast<rep>(items.size());
    items.emplace_back(std::forward<Args>(args)...);
    return IdT(at);
  }

  Count<IdT> size() const { return Count<IdT>(static_cast<rep>(items.size())); }

  // Every id, in the order pushed.
  auto ids() const { return size().ids(); }

  T &operator[](IdT id) [[clang::lifetimebound]] { return items[id.index()]; }
  const T &operator[](IdT id) const [[clang::lifetimebound]] { return items[id.index()]; }
  template <std::integral I>
  T &operator[](I) = delete("index by the id its push minted");
  template <std::integral I>
  const T &operator[](I) const = delete("index by the id its push minted");

private:
  footprint::Vector<T> items;
};

// A set of ids that only rises: no member leaves it and it has no reset, so
// a marking over it is monotone by its API, and a loop that pushes an id
// only when it rose ends after each id rose once. One bit per id, in words.
template <class IdT>
class BitSet {
  using Word = std::uint64_t;
  static constexpr std::size_t wordBits = std::numeric_limits<Word>::digits;

public:
  explicit BitSet(Count<IdT> n)
      : count(n), words((std::size_t{n.value()} + wordBits - 1) / wordBits) {}

  Count<IdT> size() const { return count; }

  bool test(IdT id) const { return (words[wordOf(id)] & bitOf(id)) != 0; }

  // Adds `id`; whether the set rose.
  [[nodiscard]] Changed raise(IdT id) {
    Word &word = words[wordOf(id)];
    if ((word & bitOf(id)) != 0)
      return Changed::No;
    word |= bitOf(id);
    return Changed::Yes;
  }

  friend bool operator==(const BitSet &, const BitSet &) = default;

private:
  static std::size_t wordOf(IdT id) { return id.index() / wordBits; }
  static Word bitOf(IdT id) { return Word{1} << (id.index() % wordBits); }

  Count<IdT> count;
  footprint::Vector<Word> words;
};

// The slots of a set of owners that differ in arity, numbered as one set:
// owner o's slot at position p, each owner's slots after the one before's,
// so a marking over every owner's slots (every parameter of a program,
// every value of each context of a solve) is one graph over dense ids. It
// is `SlotId`'s minter (`Tag::Minter` names it), built whole, each owner's
// arity asked of `arityOf` in id order, so a slot id in hand is in range by
// construction.
//
// A position is a number below its owner's arity, or a typed id of the
// owner's own numbering (a value among a body's), read by its number.
template <class P>
concept SlotPosition = std::unsigned_integral<P> || requires(P position) {
  { position.index() } -> std::unsigned_integral;
};

template <class OwnerId, class SlotId>
class Slots {
  using rep = typename SlotId::rep;

public:
  template <class ArityOf>
    requires std::invocable<ArityOf &, OwnerId> &&
             std::unsigned_integral<std::invoke_result_t<ArityOf &, OwnerId>>
  Slots(Count<OwnerId> owners, ArityOf arityOf) {
    number(owners, arityOf);
  }

  Count<SlotId> size() const { return Count<SlotId>(total); }

  rep arity(OwnerId owner) const { return first[owner.index() + 1] - first[owner.index()]; }

  template <SlotPosition P>
  SlotId at(OwnerId owner, P position) const {
    rep offset = static_cast<rep>(positionOf(position));
    assert(offset < arity(owner) && "a slot's position is below its owner's arity");
    return SlotId(first[owner.index()] + offset);
  }

  // Every slot of `owner`, in position order.
  auto of(OwnerId owner) const {
    return std::views::iota(first[owner.index()], first[owner.index() + 1]) |
           std::views::transform([](rep at) { return SlotId(at); });
  }

private:
  template <class ArityOf>
  void number(Count<OwnerId> owners, ArityOf &arityOf) {
    first.reserve(std::size_t{owners.value()} + 1);
    for (OwnerId owner : owners.ids()) {
      first.push_back(total);
      total += static_cast<rep>(std::invoke(arityOf, owner));
    }
    first.push_back(total);
  }

  template <SlotPosition P>
  static auto positionOf(P position) {
    if constexpr (std::unsigned_integral<P>)
      return position;
    else
      return position.index();
  }

  // count + 1 offsets: owner o's slots are [first[o], first[o + 1]).
  footprint::Vector<rep> first;
  rep total = 0;
};

// A fact per (owner, position) where owners differ in arity: a parameter's
// bit, a field's state. One array of rows with offsets, never a vector per
// owner. It is built whole, each owner's row asked of `rowOf` in id order,
// so the offsets are right by construction.
template <class OwnerId, class T>
class Ragged {
public:
  template <class RowOf>
    requires std::invocable<RowOf &, OwnerId> &&
             std::ranges::input_range<std::invoke_result_t<RowOf &, OwnerId>>
  Ragged(Count<OwnerId> owners, RowOf rowOf) : count(owners) {
    start.reserve(std::size_t{owners.value()} + 1);
    start.push_back(0);
    for (OwnerId owner : owners.ids()) {
      for (auto &&item : std::invoke(rowOf, owner))
        items.push_back(std::forward<decltype(item)>(item));
      start.push_back(items.size());
    }
  }

  Count<OwnerId> size() const { return count; }

  std::span<const T> operator[](OwnerId owner) const [[clang::lifetimebound]] {
    return {items.data() + start[owner.index()], items.data() + start[owner.index() + 1]};
  }
  std::span<T> operator[](OwnerId owner) [[clang::lifetimebound]] {
    return {items.data() + start[owner.index()], items.data() + start[owner.index() + 1]};
  }
  template <std::integral I>
  std::span<T> operator[](I) = delete("index by the id its minter made");
  template <std::integral I>
  std::span<const T> operator[](I) const = delete("index by the id its minter made");

private:
  Count<OwnerId> count;
  // count + 1 offsets: owner o's row is [start[o], start[o + 1]).
  footprint::Vector<std::size_t> start;
  footprint::Vector<T> items;
};

} // namespace idr

#endif // IDR_SUPPORT_ID_H
