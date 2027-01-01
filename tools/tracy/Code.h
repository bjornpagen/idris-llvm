// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#pragma once

#include <algorithm>
#include <cstring>
#include <mach-o/getsect.h>
#include <mach-o/ldsyms.h>
#include <mach-o/loader.h>
#include <vector>

// dladdr names the preceding symbol, but does not give its size. Admit only
// exact function starts in the main executable's live __text. The end of the
// section closes the final interval, never the following stubs or constants.
static uint32_t idris_trace_code_size(uint64_t address) {
    static const auto starts = []() -> std::vector<uint64_t> {
        const auto* header = &_mh_execute_header;
        const segment_command_64* link = nullptr;
        const linkedit_data_command* table = nullptr;
        auto* command = reinterpret_cast<const uint8_t*>(header + 1);
        for (uint32_t i = 0; i < header->ncmds; ++i) {
            auto* lc = reinterpret_cast<const load_command*>(command);
            if (lc->cmd == LC_SEGMENT_64) {
                auto* segment = reinterpret_cast<const segment_command_64*>(command);
                if (!strcmp(segment->segname, SEG_LINKEDIT)) link = segment;
            }
            if (lc->cmd == LC_FUNCTION_STARTS)
                table = reinterpret_cast<const linkedit_data_command*>(command);
            command += lc->cmdsize;
        }
        if (!link || !table || table->dataoff < link->fileoff ||
            uint64_t(table->dataoff) + table->datasize > link->fileoff + link->filesize) return {};
        unsigned long size;
        auto* data = getsegmentdata(header, SEG_LINKEDIT, &size);
        auto* text = getsectiondata(header, SEG_TEXT, SECT_TEXT, &size);
        if (!data || !text || !size) return {};
        const auto begin = reinterpret_cast<uint64_t>(text);
        const auto end = begin + size;
        auto* p = data + (table->dataoff - link->fileoff);
        const auto* limit = p + table->datasize;

        // LC_FUNCTION_STARTS stores positive ULEB128 deltas from __TEXT.
        std::vector<uint64_t> result;
        auto pc = reinterpret_cast<uint64_t>(header);
        while (p != limit) {
            uint64_t delta = 0;
            unsigned shift = 0;
            do {
                if (p == limit || shift >= 63) return {};
                delta |= uint64_t(*p & 127) << shift;
                shift += 7;
            } while (*p++ & 128);
            if (!delta || delta >= end - pc) {
                result.push_back(end);
                return result;
            }
            pc += delta;
            if (pc >= begin) result.push_back(pc);
        }
        return {};
    }();
    auto it = std::lower_bound(starts.begin(), starts.end(), address);
    if (it == starts.end() || *it != address || it + 1 == starts.end()) return 0;
    const auto bytes = it[1] - address;
    // Tracy requests whole functions up to 128 KiB.
    return bytes <= 128 * 1024 ? uint32_t(bytes) : 0;
}
