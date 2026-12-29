# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# The host's tools where GNU/Linux and macOS (BSD userland, MacPorts)
# differ, decided in one place: sourced by tools/toolchain.sh, and so by
# every script that sources it, including bootstrap and self-hosting.
# Sourcing it runs nothing
# that can fail. A function whose tool is missing names it
# on stderr and fails; none falls back to something weaker.
#
# On macOS coreutils come from MacPorts (sudo port install coreutils):
# /opt/local/bin, which may not be on a non-interactive shell's PATH, so
# the GNU spellings are looked for there too.

# The build requests active performance cores on Apple hosts. Including
# efficiency cores would make the default self-link exceed tool admission.
# The compiler still admits the request independently at execution time.
host_limits=${IDRIS_LLVM_NCPU:-}
case $host_limits in '' | *[!0-9]*) host_limits= ;; *) [ "$host_limits" -gt 0 ] 2>/dev/null || host_limits= ;; esac
if [ "$(uname -s)" = Darwin ]; then
  ncpu=$(sysctl -n hw.ncpu 2>/dev/null) || ncpu=1
  [ -n "$host_limits" ] || host_limits=$(sysctl -n hw.physicalcpu hw.activecpu hw.perflevel0.physicalcpu 2>/dev/null) || :
else
  ncpu=$(getconf _NPROCESSORS_ONLN 2>/dev/null) || ncpu=1
fi
case $ncpu in '' | *[!0-9]* | 0) ncpu=1 ;; esac
ncpu_total=$ncpu
for host_count in $host_limits; do
  if [ "$host_count" -gt 0 ] && [ "$host_count" -lt "$ncpu" ]; then ncpu=$host_count; fi
done

# host_path NAME...: the first of NAME that is on PATH or in MacPorts'
# bin, printing its path, or nothing.
host_path() {
  for host_path_name in "$@"; do
    if host_path_found=$(command -v "$host_path_name" 2> /dev/null); then
      printf '%s\n' "$host_path_found"
      return 0
    fi
    if [ -x "/opt/local/bin/$host_path_name" ]; then
      printf '%s\n' "/opt/local/bin/$host_path_name"
      return 0
    fi
  done
  return 1
}

# Snapshot and select the native tool from the same set of inputs.
dev_source_paths() {
  find tools/idris -name 'build*' -prune -o -type f \
    \( -name '*.idr' -o -name '*.ipkg' -o -path tools/idris/MetalProbe.m \) -print0
}

dev_sources() (
  cd "$1"
  mkdir -p "$2/Core" "$2/Array"
  dev_source_paths > "$2/inputs"
  tar -cf "$2/tool.tar" --null -T "$2/inputs"
  tar -xf "$2/tool.tar" -C "$2" --strip-components=2
  rm "$2/inputs" "$2/tool.tar"
  cp compiler/checker/src/Core/ParallelCheck.idr "$2/Core/"
  cp libs/idris-array/Array/Gpu.idr "$2/Array/"
)

# The macOS host's developer directory: Xcode's command line tools
# (xcode-select --install), whose compilers and SDK the toolchain is built
# with and against, whichever developer directory xcode-select names. With
# Xcode's selected, xcrun and cc give Xcode's SDK and clang, and two Macs
# with the same command line tools build against two SDKs and share no
# compile in the cache.
macos_developer_dir=/Library/Developer/CommandLineTools

# macos_sdk WHAT: the command line tools' macOS SDK, its path or its
# version (xcrun's --show-sdk-WHAT).
macos_sdk() {
  DEVELOPER_DIR=$macos_developer_dir xcrun --sdk macosx "--show-sdk-$1"
}

# coreutils' timeout, which kills what it ran with everything that started
# (it runs it in a process group of its own): `timeout` on Linux, and on
# macOS coreutils' `gtimeout` from MacPorts. Empty when there is none;
# every caller stops then, since without it a command could hang.
timeout_cmd=$(host_path timeout gtimeout) || timeout_cmd=
timeout_missing="no timeout command (coreutils; on macOS: sudo port install coreutils, for gtimeout)"

# coreutils' date, whose %N is the nanoseconds: `date` on Linux, and on
# macOS coreutils' `gdate` from MacPorts (macOS's own date has no %N).
case $(uname -s) in
  Darwin) date_cmd=$(host_path gdate) || date_cmd= ;;
  *) date_cmd=$(host_path date) || date_cmd= ;;
esac

# sha256 [FILE...]: each FILE's SHA-256 (stdin's without one): coreutils'
# sha256sum on Linux, and on macOS coreutils' `gsha256sum` from MacPorts
# (not the `sha256sum` macOS ships on recent releases, which is another
# tool).
case $(uname -s) in
  Darwin)
    sha256_tool=$(host_path gsha256sum) || sha256_tool=
    sort_tool=$(host_path gsort) || sort_tool=
    mv_tool=$(host_path gmv) || mv_tool=
    lock_directory() { /usr/bin/lockf -s -t 0 "$1"; }
    ;;
  *)
    sha256_tool=$(host_path sha256sum) || sha256_tool=
    sort_tool=$(host_path sort) || sort_tool=
    mv_tool=$(host_path mv) || mv_tool=
    lock_directory() { flock -n -E 75 "$1"; }
    ;;
esac
sha256() {
  [ -n "$sha256_tool" ] || { echo "no sha256sum (coreutils; on macOS: sudo port install coreutils, for gsha256sum)" >&2; return 1; }
  "$sha256_tool" "$@"
}

# peak_memory FILE CMD...: runs CMD as this shell's child, its output and
# exit status its own (128 plus the signal that killed it), and writes to
# FILE, in KiB on one line, the most memory CMD's process held at once, as
# the kernel accounts for it:
# - on macOS, its peak physical footprint: the lifetime maximum of the
#   kernel's footprint ledger for the process (the memory it dirtied, and
#   what of that the kernel compressed or swapped), which /usr/bin/time -l
#   reports as "peak memory footprint". The ledger is the process's own: a
#   process CMD starts is not counted, so CMD is the process whose memory
#   is wanted, never a shell or a timeout in front of it.
# - on Linux, which keeps no footprint ledger, its peak resident set size,
#   which counts the clean file pages it maps too, or that of a process it
#   waited for, whichever is larger. GNU time's %M reports it in KiB.
case $(uname -s) in
  Darwin)
    memory_metric="peak physical footprint"
    peak_memory() {
      peak_memory_file=$1
      shift
      peak_memory_status=0
      /usr/bin/time -l -o "$peak_memory_file.rusage" "$@" || peak_memory_status=$?
      awk '$2 == "peak" && $3 == "memory" && $4 == "footprint" { print int($1 / 1024); found = 1 }
           END { if (!found) exit 1 }' "$peak_memory_file.rusage" > "$peak_memory_file" ||
        echo "peak_memory: /usr/bin/time -l reported no peak memory footprint" >&2
      rm -f "$peak_memory_file.rusage"
      return "$peak_memory_status"
    }
    ;;
  *)
    memory_metric="peak RSS"
    peak_memory() {
      peak_memory_file=$1
      shift
      /usr/bin/time -q -f '%M' -o "$peak_memory_file" -- "$@"
    }
    ;;
esac
