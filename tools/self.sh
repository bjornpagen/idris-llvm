#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# tools/self.sh [1|2|3] after make build self-deps. One producer directory
# supplies both executables to a stage. Only a complete fixed point becomes
# visible to clients. Interrupted runs keep their own diagnostics and UIRs.
set -efu
unset CDPATH
root=$(cd "$(dirname "$0")/.." && pwd -P)
. "$root/tools/toolchain.sh"
: "${timeout_cmd:?$timeout_missing}"
last=${1-3}
case "$#:$last" in 0:3|1:[123]) ;; *) echo "usage: tools/self.sh [1|2|3]" >&2; exit 2 ;; esac

mkdir -p "$root/build/self"
run=$(mktemp -d "$root/build/self/run.XXXXXXXX")
echo "==> $run"
mkdir "$run/src" "$run/stage0" "$run/client"
ln -s "$toolchain" "$run/.toolchain"
runtime=${IDRIS_LLVM_RUNTIME_DIR:-$dev_prefix/runtime}
export IDRIS_LLVM_ROOT="$run" IDRIS_LLVM_RUNTIME_DIR="$run/build/dev/runtime"
mkdir -p "$IDRIS_LLVM_RUNTIME_DIR/wasm64-unknown-unknown"
export IDRIS2_PREFIX="$run/prefix" PATH="$chez_prefix/bin:$llvm_bin:$PATH"
unset IDRIS2_PACKAGE_PATH

# Both manifests declare all direct imports. Freeze their entry points and
# package arguments with the source snapshot before invoking either seed.
plan() {
  dir=${1%/*}
  files=$(awk -v plan="$run/plan" '
    { sub(/--.*/, "") }
    $1 == "depends" { gsub(/,/, " "); for (i=3; i<=NF; i++)
                      if ($i != "base") flags = flags " -p " $i }
    $1 == "main" { main = $3; gsub(/\./, "/", main) }
    $1 == "executable" { exe = $3 }
    $1 == "sourcedir" { src = $3; gsub(/"/, "", src) }
    $1 == "modules" { mods = 1; sub(/^modules/, ""); print src, exe }
    mods { gsub(/[,=]/, " "); gsub(/\./, "/")
           for (i=1; i<=NF; i++) print $i ".idr" }
    END { if (!exe || !main || !src || !mods) exit 1; print exe, main ".idr" flags >> plan }
  ' "$1")
  # Copy only declared sources. A local source hides the installed TTC.
  set -- $files
  src=$dir/$1 dst=$run/src/$2
  shift 2
  mkdir "$dst"
  tar -chf "$run/sources.tar" -C "$src" "$@"
  tar -xf "$run/sources.tar" -C "$dst"
  rm "$run/sources.tar"
}

snapshot() {
  cp -RL "$checkout_prefix" "$run/prefix"
  cp "$root/toolchain.lock.json" "$run/client"
  cp "$root/tools/host.sh" "$run/"
  for input in $runtime_inputs; do
    cp "$runtime/$input" "$IDRIS_LLVM_RUNTIME_DIR/$input"
  done
  for engine in "$idris_llvm_front" "$idris_llvm"; do
    cp -RL "$engine" "${engine}_app" "$run/stage0/"
    launcher=$run/stage0/${engine##*/}
    # Native binaries have no Chez launcher. A deployment left in a seed
    # directory must never turn stage 1 into another native stage.
    [ "$(head -c 2 "$launcher")" = '#!' ] && [ -s "${launcher}_app/${engine##*/}.so" ] ||
      { echo "expected pinned Chez seed at $engine" >&2; exit 1; }
  done
  plan "$root/compiler/front/idris-llvm-front.ipkg"
  plan "$root/compiler/uop/idris-llvm-emit.ipkg"
}

# Measure the process inside timeout, and forward signals to its group.
phase() {
  label=$1
  shift
  log=$out/$label
  started=$(date +%s)
  "$timeout_cmd" -k 10 3600 sh -c '. "$0"; peak_memory "$@"' \
    "$run/host.sh" "$log-kib" "$@" > "$log-stdout" 2> "$log-stderr" &
  child=$!
  trap 'kill -TERM "$child" 2>/dev/null || :; wait "$child" || :; exit 1' HUP INT TERM
  status=0
  wait "$child" || status=$?
  trap - HUP INT TERM
  seconds=$(($(date +%s) - started))
  echo "$seconds" > "$log-seconds"
  echo "${out##*/} $label exited $status in ${seconds}s, peak $(cat "$log-kib") KiB"
  if [ "$status" -ne 0 ]; then
    tail -30 "$log-stderr" >&2
    exit "$status"
  fi
}

compile() {
  name=$1
  main=$2
  shift 2
  module=$out/$name.uirm
  phase "front-$name" "$prev/idris-llvm-front" --source-dir "$PWD" --prefix "$run/prefix" \
    "$@" -o "$module" "$PWD/$main"
  phase "emit-$name" "$prev/idris-llvm" --stats "$module" -o "$out/$name"
}

stage() {
  prev=$run/stage$(($1 - 1))
  out=$run/stage$1
  mkdir "$out"
  # ThinLTO may reuse work within a link, never across different stages.
  export TMPDIR=$out
  while read -r name main packages; do
    cd "$run/src/$name"
    # The plan contains only -p and package names.
    compile "$name" "$main" $packages
  done < "$run/plan"
}

compare() {
  while read -r name main packages; do
    a=$run/stage2/$name
    b=$run/stage3/$name
    cmp "$a" "$b"
    cmp "$a.uirm" "$b.uirm"
    [ -s "$a.uirm" ] && [ -n "$(find "$a.uirm.idris-build" -name '*.ttc' -print -quit)" ] ||
      { echo "empty UIRM or TTC tree for $name" >&2; exit 1; }
    diff -rq "$a.uirm.idris-build" "$b.uirm.idris-build"
  done < "$run/plan"
}

client() {
  out=$run/client
  export TMPDIR=$out
  cd "$out"
  cat > Main.idr <<'IDR'
module Main

import Language.JSON
import System

%default total

main : IO ()
main = do
  [_, contents] <- getArgs | _ => exitFailure
  Just (JString revision) <- pure (parse contents >>= lookup "llvm" >>= lookup "revision")
    | _ => exitFailure
  putStrLn revision
IDR
  compile revision Main.idr -p idris-json --total
  phase run "$out/revision" "$(cat toolchain.lock.json)"
}

# A stable path to two executables is published in a single rename.
publish() {
  python3 -I - "$run" <<'PY'
import json, os, pathlib, sys
run = pathlib.Path(sys.argv[1])
client = run / "client"
revision = json.loads((client / "toolchain.lock.json").read_bytes())["llvm"]["revision"]
if (client / "run-stdout").read_text() != revision + "\n":
    sys.exit("native client returned an incorrect LLVM revision")
link = run / "native"
link.symlink_to(run.name + "/stage3")
os.replace(link, run.parent / "native")
PY
}

cd "$root"
compiler_identity "$runtime" > "$run/identity"
test -s "$run/identity"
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
compiler_identity "$runtime" > "$run/finished"
cmp "$run/identity" "$run/finished" ||
  { echo "compiler inputs changed during self-hosting" >&2; exit 1; }
publish
echo "stage 2 = stage 3 for both compilers, native client succeeded"
