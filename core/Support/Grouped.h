// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// A fact per (owner, position) laid out from pairs met in any order: a
// reading that meets each fact where it stands in the IR, never in its
// owner's order, hands its pairs here, and the rows come out of one
// counting sort on the owner, each owner's facts in the order they were
// met. Linear in the owners and the pairs, with no two pairs compared, so
// a reading that collects its pairs in one walk lays them out in one more.
#ifndef IDR_SUPPORT_GROUPED_H
#define IDR_SUPPORT_GROUPED_H

#include "idr/Support/Footprint.h"
#include "idr/Support/Id.h"

#include <cstddef>
#include <ranges>
#include <span>
#include <utility>
#include <vector>

namespace idr {

// The rows of `pairs` over `owners`: each owner's row the seconds of its
// pairs, in the order given.
template <class OwnerId, class T, class Alloc>
Ragged<OwnerId, T> grouped(Count<OwnerId> owners,
                           const std::vector<std::pair<OwnerId, T>, Alloc> &pairs) {
  // Each owner's first place, one past the last owner's included.
  footprint::Vector<std::size_t> start(std::size_t{owners.value()} + 1, 0);
  for (const std::pair<OwnerId, T> &each : pairs)
    ++start[each.first.index() + 1];
  for (std::size_t at = 1; at < start.size(); ++at)
    start[at] += start[at - 1];
  // The pair each place holds: each owner's next free place taken in turn.
  footprint::Vector<std::size_t> next(start.begin(), start.end() - 1);
  footprint::Vector<std::size_t> placed(pairs.size());
  for (std::size_t at = 0; at < pairs.size(); ++at)
    placed[next[pairs[at].first.index()]++] = at;
  return Ragged<OwnerId, T>(owners, [&](OwnerId owner) {
    std::size_t first = start[owner.index()];
    return std::span<const std::size_t>(placed).subspan(first, start[owner.index() + 1] - first) |
           std::views::transform([&](std::size_t at) -> const T & { return pairs[at].second; });
  });
}

} // namespace idr

#endif // IDR_SUPPORT_GROUPED_H
