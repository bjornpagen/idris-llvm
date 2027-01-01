// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#include "TracyFileRead.hpp"
#include "TracyWorker.hpp"
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string_view>
#include <vector>

int main(int argc, char** argv) try {
    if (argc != 2) {
        std::cerr << "usage: tracy-check CAPTURE.tracy\n";
        return 2;
    }
    std::unique_ptr<tracy::FileRead> file(tracy::FileRead::Open(argv[1]));
    if (!file) throw std::runtime_error("cannot open capture");
    tracy::Worker worker(*file, tracy::EventType::All, false);

    // Inspect the recorded timelines directly. The summary tables omit both
    // open zones and valid zones that begin and end in the same clock tick.
    auto idris = [&](const auto& location) {
        return location.line && std::string_view(worker.GetString(location.file)).ends_with(".idr");
    };
    size_t zones = 0, open = 0, zoneStacks = 0, mapped = 0;
    std::vector<const decltype(tracy::ThreadData::timeline)*> lists;
    for (auto thread : worker.GetThreadData()) lists.push_back(&thread->timeline);
    while (!lists.empty()) {
        auto list = lists.back();
        lists.pop_back();
        if (list->empty()) continue;
        // ReadTimeline stores ZoneEvent objects directly in a loaded trace.
        if (!list->is_magic()) throw std::runtime_error("unexpected timeline storage");
        auto data = reinterpret_cast<const tracy::ZoneEvent*>(list->data());
        for (size_t i = 0; i < list->size(); ++i) {
            const auto& zone = data[i];
            ++zones;
            mapped += idris(worker.GetSourceLocation(zone.SrcLoc()));
            open += !zone.IsEndValid() || zone.End() < zone.Start();
            zoneStacks += worker.HasZoneExtra(zone) && worker.GetZoneExtra(zone).callstack.Val();
            if (zone.HasChildren()) lists.push_back(&worker.GetZoneChildren(zone.Child()));
        }
    }
    // A recorded stack can be shared by many events. Resolve each only once.
    std::vector<bool> hasSource(worker.GetCallstackPayloadCount() + 1);
    for (size_t i = 1; i < hasSource.size(); ++i) {
        for (auto pc : worker.GetCallstack(i)) {
            if (auto frame = worker.GetCallstackFrame(pc)) {
                for (unsigned j = 0; j < frame->size; ++j) {
                    if (idris(frame->data[j])) hasSource[i] = true;
                }
            }
            if (hasSource[i]) break;
        }
    }
    size_t allocs = 0, frees = 0, allocStacks = 0, freeStacks = 0, allocSource = 0, freeSource = 0;
    for (const auto& pool : worker.GetMemNameMap()) {
        for (const auto& event : pool.second->data) {
            ++allocs;
            frees += event.TimeFree() >= 0;
            allocStacks += event.CsAlloc() != 0;
            freeStacks += event.csFree.Val() != 0;
            allocSource += hasSource.at(event.CsAlloc());
            freeSource += hasSource.at(event.csFree.Val());
        }
    }
    size_t named = 0;
    for (const auto& item : worker.GetCallstackFrameMap()) {
        auto frame = item.second;
        if (!frame) continue;
        for (unsigned i = 0; i < frame->size; ++i) {
            std::string_view name(worker.GetString(frame->data[i].name));
            named += !name.empty() && name.front() != '[';
        }
    }
    std::cout << "zones\t" << zones << "\nopen_zones\t" << open
              << "\nzone_stacks\t" << zoneStacks << "\nallocations\t" << allocs
              << "\nfrees\t" << frees << "\nallocation_stacks\t" << allocStacks
              << "\nfree_stacks\t" << freeStacks << "\nnamed_frames\t" << named
              << "\nidris_zones\t" << mapped << "\nallocations_with_idris_frame\t" << allocSource
              << "\nfrees_with_idris_frame\t" << freeSource
              << "\nsamples\t" << worker.GetCallstackSampleCount()
              << "\nmessages\t" << worker.GetMessages().size()
              << "\nlock_events\t" << worker.GetLockCount() << "\nplot_points\t" << worker.GetPlotCount()
              << "\nsource_files\t" << worker.GetSourceFileCacheCount() << '\n';
    // A program can reuse one unsampled address for the entire recording.
    const bool recorded = zones || allocs || worker.GetCallstackSampleCount() || worker.GetPlotCount();
    return open || zones != worker.GetZoneCount() || !recorded;
} catch (const std::exception& e) {
    std::cerr << "tracy-check: " << e.what() << '\n';
    return 1;
}
