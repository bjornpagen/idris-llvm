#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Exercise both allocation policies against the actual saved event stream.
set -eu
[ "$#" = 2 ] || { echo "usage: $0 COMPILER TRACE_RUNTIME" >&2; exit 2; }
root=$(CDPATH= cd "$(dirname "$0")/../.." && pwd -P)
. "$root/tools/toolchain.sh"
out=$(CDPATH= cd "${IDRIS_LLVM_TRACY_DIR:-$root/build/tracy-0.15.1}" && pwd -P)
export IDRIS_LLVM_TRACY_DIR="$out"
rt=$(CDPATH= cd "$2" && pwd -P)
work=$(mktemp -d "$out/probe.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
compiler=$1
prefix=${IDRIS2_PREFIX:-$(dirname "$compiler")/prefix}
flags=$("$timeout_cmd" 15 "$compiler" --tool-processes=1 --print-link-flags)
cp "$rt/tracy/libidris_rt.a" "$work/libidris_rt.a"
"$timeout_cmd" 15 "$llvm_bin/llvm-ar" d "$work/libidris_rt.a" idris_rt.o
for checked in 0 1; do
  if [ "$checked" = 1 ]; then
    set -- "$rt/libidris_trace.a" "$rt/tracy/libidris_rt_checked.a"
  else
    set -- "$rt/tracy/idris_rt.thin.o" "$rt/libidris_trace.a" "$work/libidris_rt.a"
  fi
  file=$work/cells$checked
  "$timeout_cmd" 90 "$llvm_bin/clang" $flags -Wl,-u,___cyg_profile_func_enter -I"$root/runtime" -I"$root/runtime/Tables" \
    "-DIDRIS_RT_CHECKED=$checked" "$root/tools/tracy/probe.c" "$@" -o "$file"
  "$timeout_cmd" 15 "$file" 4096 > "$file.expected"
  "$timeout_cmd" 60 "$root/tools/tracy/capture" "$file.tracy" "$file" 4096 > "$file.out"
  cmp "$file.expected" "$file.out"
  "$timeout_cmd" 60 "$out/tracy-check" "$file.tracy"
  "$timeout_cmd" 60 "$out/mcp/.venv/bin/python" -IB - "$out/mcp" "$file.tracy" "$checked" <<'PY'
import sys, time
sys.path.insert(0, sys.argv[1])
import TracyServerBindings as tracy
f = tracy.open_file(sys.argv[2])
w = tracy.create_worker_from_file(f)
while not w.is_background_done():
    time.sleep(.05)
pools = {p.name: p for p in w.get_memory_pools()}
events = w.get_memory_events(pools["Idris cells"].alloc_count, "Idris cells")
assert not pools["Idris cells"].usage
turns = [x for x in events if x["size"] == 40]
assert len(turns) == 4096
assert len({x["ptr"] for x in turns}) == (4096 if int(sys.argv[3]) else 1)
last = {}
for event in events:
    assert last.get(event["ptr"], 0) <= event["time_alloc"] <= event["time_free"]
    assert event["callstack_idx"] and event["free_callstack_idx"]
    last[event["ptr"]] = event["time_free"]
assert any("body" in frame["name"] for frame in w.get_callstack_frames(turns[0]["callstack_idx"]))
assert w.get_lock_count() > 0
launch = next(m for m in w.get_messages() if m.text.startswith("Process sh pid="))
status = next(m for m in w.get_messages() if m.text == "Child " + launch.text.split()[-1] + " status=7")
wait, = [z for z in w.get_zone_records("Child process wait") if z["text"] == launch.text]
assert wait["thread"] == launch.thread == status.thread and wait["callstack_idx"]
assert wait["start"] <= launch.time <= status.time <= wait["start"] + wait["duration"]
PY
done
"$timeout_cmd" 90 "$root/tools/tracy/analyze" "$work/cells0.tracy" "$work/cells1.tracy"

# The C probe cannot establish where the compiler places an Idris worker.
# Use a path with spaces and a non-ASCII character in the LLVM string table.
src="$work/Idris ß"
mkdir "$src"
cat > "$src/Main.idr" <<'IDR'
module Main
import Data.List

countLoop : Nat -> (Int -> Int) -> Int -> Int
countLoop Z f z = z
countLoop (S k) f z = 1 + countLoop k f (f z)

main : IO ()
main = do
  line <- getLine
  let n = the Nat (cast line)
  printLn (countLoop n (if n > 3 then (+ 1) else (+ 2)) 0)
  printLn (sort [n, 1, n + 1])
IDR
# Tracy caches only files older than the executable in whole seconds.
touch -t 200001010000 "$src/Main.idr"
check_source() {
  dest=$work/$1
  shift
  mkdir "$dest"
  "$timeout_cmd" 120 "$compiler" "$@" --tool-processes=1 --cgu=1 --tracy --runtime-dir="$rt" \
    --prefix "$prefix" --source-dir "$src" "$src/Main.idr" -o "$dest/program"
  # An unrelated file in the capture directory must not stand in for an
  # installed module whose package sources are unavailable.
  mkdir "$dest/Data"
  echo 'module Data.List' > "$dest/Data/List.idr"
  touch -t 200001010000 "$dest/Data/List.idr"
  (cd "$dest"
    export IDRIS_LLVM_ROOT="$PWD" IDRIS2_PREFIX="$PWD/prefix"
    printf '401\n' | "$timeout_cmd" 60 "$root/tools/tracy/capture" sources.tracy ./program > result)
  printf '802\n[1, 401, 402]\n' | cmp - "$dest/result"
  "$timeout_cmd" 60 "$out/tracy-check" "$dest/sources.tracy" > "$dest/counts"
  cat "$dest/counts"
  "$timeout_cmd" 60 "$out/mcp/.venv/bin/python" -IB - "$out/mcp" "$dest" "$src/Main.idr" <<'PY'
from pathlib import Path
import sys, time
sys.path.insert(0, sys.argv[1])
import TracyServerBindings as tracy
work, source = map(Path, sys.argv[2:])
counts = dict(line.split() for line in (work / "counts").read_text().splitlines())
f = tracy.open_file(str(work / "sources.tracy"))
w = tracy.create_worker_from_file(f)
while not w.is_background_done():
    time.sleep(.05)
zones = w.get_zone_counts()
assert sum(zones.values()) == w.get_zone_count() == int(counts["zones"])
assert w.get_callstack_frames(0) == [] and w.get_callstack_frames(2**32 - 1) == []
threads = {t["id"] for t in w.get_threads()}
for label, n in zones.items():
    rows = w.get_zone_occurrences_with_thread(label)
    assert len(rows) == n and rows == sorted(rows)
    assert all(duration >= 0 and tid in threads for _, duration, tid in rows)
    assert w.get_zone_occurrences_with_thread(label, 7) == rows[:7]
    assert w.get_zone_occurrences(label) == [(t, d) for t, d, _ in rows]
    assert w.get_zone_durations(label) == [d for _, d, _ in rows]
    records = w.get_zone_records(label, n)
    assert [(r["start"], r["duration"], r["thread"]) for r in records] == rows
    assert w.get_zone_records(label, 7) == records[:7] and not w.get_zone_records(label, 0)
    assert all(r["callstack_idx"] and r["text"] for r in records)
    assert [r["text"] for r in records] == w.get_zone_annotations(label, n)
    assert [w.get_callstack_frames(r["callstack_idx"]) for r in records] == w.get_zone_callstacks(label, n)
locations = w.get_all_zone_source_locations()
if work.name == "dispatch":
    # Keep both an application with one source and the choice of two
    # functions passed to countLoop. Only the former has a unique owner.
    applications = [r for label, n in zones.items() for r in w.get_zone_records(label, n)
                    if r["text"].startswith("__idris_apply_clos_")]
    assert any(r["function"].startswith("lambda in ") and r["line"] > 0 for r in applications)
    assert any(not r["file"] and r["line"] == 0 for r in applications)
files = {row["file"] for row in locations.values() if row["file"].endswith(".idr")}
cache = w.get_source_file_cache()
installed = [row for row in locations.values() if row["function"].startswith("Data.List.")]
assert installed and not any(row["file"] for row in installed)
assert not any(path.endswith("Data/List.idr") for path in cache)
assert 0 < len(files) <= len(cache) == int(counts["source_files"])
assert cache[str(source.resolve())] == source.stat().st_size
assert w.get_source_file(str(source.resolve())) == source.read_bytes()
assert w.get_source_file(str(work / "counts")) is None
assert w.get_source_file(str(source.resolve()) + "\0missing") is None
name, = [n for n, row in locations.items() if row["function"] == "Main.countLoop"]
row = locations[name]
assert Path(row["file"]) == source.resolve() and row["line"] == 4 and "[4:1]" in name
assert all(r["file"] == row["file"] and r["line"] == row["line"]
           for r in w.get_zone_records(name, zones[name]))
bases = {frame["addr"] for stack in w.get_zone_callstacks(name, zones[name]) for frame in stack
         if frame["file"] == row["file"] and frame["line"] == row["line"]
         and frame["name"].split(" + ")[0] == row["function"]}
inventory = w.code_inventory()
assert 0 < inventory["with_code"] <= inventory["symbols"]
symbol = next(s for s in w.find_symbols(row["function"]) if s["addr"] in bases and s["code_size"])
addr = symbol["addr"]
assert len(w.get_symbol_code(addr)) == symbol["code_size"] == symbol["size"]
asm = w.disassemble_symbol(addr)
assert [pc for pc, op, _ in asm if op] == list(range(addr, addr + symbol["size"], 4))
assert w.disassemble_symbol(addr, max_instructions=2) == asm[:2]
assert w.get_symbol_code(0) is None
try:
    w.disassemble_symbol(0)
except ValueError as e:
    assert "No recorded machine code" in str(e)
else:
    raise AssertionError("decoded bytes absent from capture")
PY
}
check_source release
check_source checked --checked
check_source dispatch --no-opt --no-lto

# A package can live under an arbitrary source root. Renaming that root
# must not change eligibility, and two candidate files give no location.
cd "$work/dispatch"
export IDRIS2_PREFIX="$PWD/prefix"
mkdir -p "packages/first/pkg tree/Data" "packages/second/Data"
cp "$prefix/../packages/base/Data/List.idr" "packages/first/pkg tree/Data/List.idr"
cp "packages/first/pkg tree/Data/List.idr" packages/second/Data/
printf 'first/pkg tree\n' > packages/source-roots
for mode in unique ambiguous; do
  printf '401\n' | "$timeout_cmd" 60 "$root/tools/tracy/capture" --overview "$mode.tracy" ./program > "$mode.out"
  cmp result "$mode.out"
  printf 'second\n' >> packages/source-roots
done
"$timeout_cmd" 60 "$out/mcp/.venv/bin/python" -IB - "$out/mcp" <<'PY'
from pathlib import Path
import sys, time
sys.path.insert(0, sys.argv[1])
import TracyServerBindings as tracy
for stem, expected in (("unique", str(Path("packages/first/pkg tree/Data/List.idr").resolve())), ("ambiguous", "")):
    f = tracy.open_file(stem+".tracy")
    w = tracy.create_worker_from_file(f)
    while not w.is_background_done():
        time.sleep(.05)
    counts = w.get_zone_counts()
    assert sum(counts.values()) == w.get_zone_count()
    rows = list(w.get_all_zone_source_locations().values())
    assert {r["file"] for r in rows if r["function"].startswith("Data.List.")} == {expected}
    assert any("countLoop" in name for name in counts)
    assert not any(" / Main." in name for name in counts)
PY
