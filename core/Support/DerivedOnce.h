// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// A fact a uniqued storage derives the first time a reader asks, and keeps:
// never in the storage's construction, which MLIR runs under the uniquer's
// lock, where a derivation that makes a type would take that lock again,
// and which most such facts are never asked of. Filled and read with no
// lock of MLIR's: two workers that ask at once derive it once, the second
// waiting for the first, and every reader after reads it whole. Kept in the
// storage itself, so what it holds is freed with the storage. A fact derived
// from the same fact of the storages this one holds (a constant's verdict,
// from the constants it holds) asks first which of those are derived, and
// derives them before its own, so no derivation runs inside another however
// deep the storages nest.
#ifndef IDR_SUPPORT_DERIVED_ONCE_H
#define IDR_SUPPORT_DERIVED_ONCE_H

#include <atomic>
#include <cassert>
#include <concepts>
#include <mutex>
#include <type_traits>

namespace idr {

template <class T>
class DerivedOnce {
public:
  template <std::invocable Derive>
    requires std::is_assignable_v<T &, std::invoke_result_t<Derive>>
  const T &get(Derive &&derive) const {
    std::call_once(once, [&] {
      value = derive();
      done.test_and_set(std::memory_order_release);
    });
    return value;
  }

  // Whether the fact is derived already. A reader that sees it not yet
  // derived while another thread derives it waits in `get`, as every
  // reader does.
  bool derived() const { return done.test(std::memory_order_acquire); }

  // The fact, once derived() has said it is: what the derivation wrote
  // before it said so.
  const T &known() const {
    assert(derived() && "a fact is read as known only once derived");
    return value;
  }

private:
  mutable std::once_flag once;
  mutable T value;
  mutable std::atomic_flag done;
};

} // namespace idr

#endif // IDR_SUPPORT_DERIVED_ONCE_H
