#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# tools/self.sh [1|2|3] with the hosted compiler installed.
# Only a complete fixed point becomes visible to clients. Interrupted runs
# keep their own diagnostics and canonical requests.
set -efu
unset CDPATH
root=$(cd "$(dirname "$0")/.." && pwd -P)
. "$root/tools/toolchain.sh"
: "${timeout_cmd:?$timeout_missing}"
: "${date_cmd:?need coreutils date}"
: "${mv_tool:?need coreutils mv}"
: "${IDRIS_LLVM_HOSTED:?run ./dev build to publish the hosted compiler}"
: "${sha256_tool:?need coreutils sha256sum}" "${sort_tool:?need coreutils sort}"
last=${1-3}
case "$#:$last" in 0:3|1:[123]) ;; *) echo "usage: tools/self.sh [1|2|3]" >&2; exit 2 ;; esac

mkdir -p "$root/build/self"
current_native() {
  selected_run "$root/build/self" native || :
}
parent=$(current_native)
run=$(mktemp -d "$root/build/self/run.XXXXXXXX")
echo "==> $run"
mkdir "$run/src" "$run/stage0" "$run/client" "$run/source"
runtime=$IDRIS_LLVM_HOSTED/runtime
export IDRIS_LLVM_ROOT="$root" IDRIS_LLVM_RUNTIME_DIR="$run/build/dev/runtime"
mkdir -p "$IDRIS_LLVM_RUNTIME_DIR/wasm64-unknown-unknown"
export PATH="$chez_prefix/bin:$llvm_bin:$PATH" TMPDIR="$run"
unset IDRIS2_PREFIX IDRIS2_PACKAGE_PATH IDRIS2_PATH IDRIS2_DATA IDRIS2_LIBS DESTDIR

# Compare the staged bytes too. Two reads of the live checkout alone
# cannot detect an intervening edit that was copied and then undone.
source_paths() {
  printf '%s\0' toolchain.lock.json dev tools/self.sh tools/toolchain.sh tools/host.sh \
    packages/device-hosts/Ml/MetalAdmission.h
  dev_source_paths
  find runtime -name target -prune -o -type f \( -name '*.rs' -o -name '*.c' -o -name '*.h' \
    -o -name '*.sh' -o -name Cargo.toml -o -name Cargo.lock \) -print0
  find compiler libs third_party/typecomb/idris .toolchain/idris2/src/libs/prelude .toolchain/idris2/src/libs/base \
    tests/packet-boundary \
    -name 'build*' -prune -o \( -name '*.idr' -o -name '*.ipkg' -o -name 'expected*' \) -print0
}

# Relative names make the same receipt meaningful in both directories.
identity() (
  export LC_ALL=C
  cd "$1"
  source_paths > "$run/paths"
  xargs -0 "$sha256_tool" -z -- < "$run/paths" > "$run/hashes"
  cd "$2"
  find -L idris-llvm idris-llvm_app -type f -print0 > "$run/seed-paths"
  xargs -0 "$sha256_tool" -z -- < "$run/seed-paths" >> "$run/hashes"
  cd "$3"
  for input in $runtime_inputs; do "$sha256_tool" -z -- "$input" >> "$run/hashes"; done
  "$sort_tool" -z "$run/hashes" > "$run/sorted"
  sum=$(sha256 < "$run/sorted")
  printf '%s\n' "${sum%% *}"
)

snapshot() {
  identity "$root" "$IDRIS_LLVM_HOSTED/exec" "$runtime" > "$run/identity"
  tar -chf "$run/source.tar" --null -T "$run/paths"
  tar -xf "$run/source.tar" -C "$run/source"
  rm "$run/source.tar"
  cp "$run/source/toolchain.lock.json" "$run/client/"
  dev_sources "$run/source" "$run/src/dev"
  "$root/tools/verify-pins.sh" lock llvm revision > "$run/client/expected"
  test -s "$run/client/expected"
  cp "$run/source/tools/host.sh" "$run/"
  for input in $runtime_inputs; do
    cp "$runtime/$input" "$IDRIS_LLVM_RUNTIME_DIR/$input"
  done
  cp -RL "$idris_llvm" "${idris_llvm}_app" "$run/stage0/"
  identity "$run/source" "$run/stage0" "$IDRIS_LLVM_RUNTIME_DIR" > "$run/staged"
  cmp "$run/identity" "$run/staged" ||
    { echo "staged files differ from the selected compiler inputs" >&2; exit 1; }
  # A native deployment left in the seed directory must never bootstrap itself.
  [ "$(head -c 2 "$run/stage0/idris-llvm")" = '#!' ] &&
    [ -s "$run/stage0/idris-llvm_app/idris-llvm.so" ] ||
    { echo "expected pinned Chez seed at $idris_llvm" >&2; exit 1; }
  # The package reader needs the original stock prefix, before stage 1.
  IDRIS_LLVM_ROOT="$root" IDRIS_LLVM_TIMEOUT="$timeout_cmd" IDRIS_LLVM_SHA256="$sha256_tool" \
    "$timeout_cmd" 300 "${IDRIS_LLVM_TOOL:-$root/dev}" self-plan "$run"
  compiler_plan "$run" || { echo "invalid compiler plan" >&2; exit 1; }
}

# Append before propagating failure so a partial self-host has the same
# index as a complete one. Paths are relative to this run, outside parity.
printf 'stage\tstep\tprogram\toutcome\tstatus\tstart_epoch_us\twall_us\tmemory_metric\tpeak_kib\ttrace\n' > "$run/phases.tsv"
record_phase() {
  finished=$("$date_cmd" +%s%6N) || return 1
  wall=$((finished - started))
  seconds=$((finished / 1000000 - started / 1000000))
  echo "$seconds" > "$log-seconds" || return 1
  peak=-
  if [ -s "$log-kib" ]; then read -r peak < "$log-kib" || peak=-; fi
  if [ "$trace" != - ] && [ ! -s "$run/$trace" ]; then trace=missing; fi
  echo "${out##*/} $label $1 $status in ${seconds}s, $memory_metric $peak KiB"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
    "${out##*/}" "$label" "${program#"$run"/}" "$1" "$status" "$started" "$wall" \
    "$memory_metric" "$peak" "$trace" >> "$run/phases.tsv"
}

# Measure the process inside timeout, and forward signals to its group.
phase() {
  label=$1
  program=$2
  shift 2
  log=$out/$label
  trace=-
  if [ "$program" = "$prev/idris-llvm" ]; then
    trace=${out##*/}/$label.trace.json
    set -- "--time-trace=$run/$trace" "$@"
  fi
  started=$("$date_cmd" +%s%6N)
  "$timeout_cmd" -k 10 3600 sh -c '. "$0"; peak_memory "$@"' \
    "$run/host.sh" "$log-kib" "$program" "$@" > "$log-stdout" 2> "$log-stderr" &
  child=$!
  status=0
  trap 'kill -TERM "$child" 2>/dev/null || :; sleep 1; kill -KILL "$child" 2>/dev/null || :; wait "$child" || status=$?; record_phase interrupted || :; exit 1' HUP INT TERM
  wait "$child" || status=$?
  trap - HUP INT TERM
  record_phase exited || echo "failed to record $log" >&2
  if [ "$status" -ne 0 ]; then
    tail -30 "$log-stderr" >&2 || :
    exit "$status"
  fi
}

compile() {
  name=$1
  main=$2
  shift 2
  phase "$name" "$prev/idris-llvm" --tool-processes="$ncpu" --no-lto-cache --stats \
    --source-dir "$PWD" --prefix "$IDRIS2_PREFIX" "$@" --save-request="$out/$name.uirm" "$PWD/$main" -o "$out/$name"
}

# Delegate interface manifest verification to parity-check so one parser and
# comparator governs both shell self-hosting and Bazel parity gates.
interfaces() {
  IDRIS_LLVM_ROOT="$root" IDRIS_LLVM_TIMEOUT="$timeout_cmd" \
    "${IDRIS_LLVM_TOOL:-$root/dev}" parity-check --check-interfaces "$run/$1.interfaces" "$2"
}

stage() {
  prev=$run/stage$(($1 - 1))
  out=$run/stage$1
  # No stage inherits even a prelude TTC from the preceding compiler.
  export IDRIS2_PREFIX="$out/prefix" TMPDIR="$out/tmp"
  mkdir -p "$IDRIS2_PREFIX" "$TMPDIR"
  cp -R "$run/packages" "$out/packages"
  cd "$out/packages"
  while read -r pkg; do
    phase "$pkg" "$prev/idris-llvm" --prefix "$IDRIS2_PREFIX" \
      --install-pkg "$pkg/$pkg.ipkg" </dev/null
    metadata=$(find "$IDRIS2_PREFIX" -name "$pkg.ipkg" -type f)
    [ -s "$metadata" ] || { echo "missing installed manifest for $pkg" >&2; exit 1; }
    interfaces "$pkg" "${metadata%/*}"
  done < "$run/packages.plan"
  cd "$run/src/$compiler"
  # The manifest supplies only -p and package names. The units decide the
  # bytes, so their count is fixed here and never follows the host.
  compile "$compiler" "$compiler_main" --cgu=16 $compiler_packages
  interfaces idris-llvm-front "$out/$compiler.idris-build/ttc"
  IDRIS_LLVM_ROOT="$root" IDRIS_LLVM_TIMEOUT="$timeout_cmd" \
    "${IDRIS_LLVM_TOOL:-$root/dev}" parity-check --classify-native "$out/$compiler"
}

# Apple's diff exits 0 after reporting a file that faces a folder. It also
# follows links, which would compare a stage with itself.
compare() {
  IDRIS_LLVM_ROOT="$root" IDRIS_LLVM_TIMEOUT="$timeout_cmd" \
    "${IDRIS_LLVM_TOOL:-$root/dev}" parity-check "$run"
}

client() (
  out=$run/client
  cd "$run/src/dev"
  compile revision Self.idr -p idris-json --total
  compile dev Main.idr -p idris-json
  cd "$out"
  phase run "$out/revision" "$(cat toolchain.lock.json)"
  cmp expected run-stdout
  # The tool works in a checkout, using the runtime from its publication.
  # Keep the independent pre-client judge for semantic-witness, matching parity-check.
  cd "$root"
  judge=${IDRIS_LLVM_TOOL:-$root/dev}
  export IDRIS_LLVM_ROOT="$root" IDRIS_LLVM_TOOL="$out/dev" IDRIS_LLVM_TIMEOUT="$timeout_cmd"
  phase dev-help "$IDRIS_LLVM_TOOL" --help
  phase dev-archive "$IDRIS_LLVM_TOOL" archive-check wrapper "$IDRIS_LLVM_RUNTIME_DIR/libidris_rt.a"
  IDRIS_LLVM_TOOL="$judge" phase semantic-witness "$judge" semantic-witness --stages \
    "$run/stage2/idris-llvm" "$run/stage2/prefix" \
    "$run/stage3/idris-llvm" "$run/stage3/prefix" \
    "$IDRIS_LLVM_RUNTIME_DIR" "$run/witness"
)

# Publish the compiler, package tree and runtime together.
publish() (
  printf '%s\n' "${run##*/}" > "$run/native.run"
  exec 9< "$root/build/self"
  lock_directory 9 || { echo "another self-host is publishing" >&2; exit 1; }
  [ "$(current_native)" = "$parent" ] ||
    { echo "another self-host already replaced the selected compiler" >&2; exit 1; }
  "$mv_tool" -Tf "$run/native.run" "$root/build/self/native.run"
)

cd "$root"
snapshot
n=1
while [ "$n" -le "$last" ]; do
  stage "$n"
  n=$((n + 1))
done
[ "$last" -eq 3 ] || exit 0
compare
prev=$run/stage3
client
cd "$root"
identity "$root" "$IDRIS_LLVM_HOSTED/exec" "$runtime" > "$run/finished"
cmp "$run/identity" "$run/finished" ||
  { echo "compiler inputs changed during self-hosting" >&2; exit 1; }
publish
echo "stage 2 = stage 3 for the compiler, request, packages and TTCs, native clients succeeded"
