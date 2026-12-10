# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# The patches this repository carries on the pinned upstreams, in one
# place: sourced, with $patch_dir set to the directory they are read from
# (upstream/, or a copy of it: a patch at <bug>/<project>.patch) and
# host.sh's sha256, by tools/bootstrap.sh, which applies them and records
# them in the inputs and stamps of the steps they change, all read from
# the one copy it makes per run, and by tools/verify-pins.sh, which
# refuses a stamp that records other patches than the tree carries for its
# step.
#
# A bug in a pinned upstream is fixed by a patch to that upstream's source,
# upstream/<bug>/<project>.patch, where <project> names the pinned source it
# applies to:
#
#   llvm    the llvm-project of toolchain.lock.json: LLVM, MLIR, clang, lld
#           and the runtimes (steps stage1, runtimes and stage2)
#   chez    Chez Scheme at the lock's revision (step chez)
#   idris   Idris 2 at third_party/Idris2's gitlink (step idris)
#   snmalloc
#           the runtime's snmalloc at third_party/snmalloc's gitlink, the
#           lock's revision (step snmalloc)
#   simdutf the runtime's simdutf at third_party/simdutf's gitlink, the
#           lock's revision (step simdutf)
#
# A bug has one patch per project it touches. The patches of a project
# apply in the order of their bugs' numbers, each to the source as the
# ones before it left it: a number is the order to file in, and a later
# patch may build on an earlier one's lines, so 100 applies after 99,
# which the names' byte order would put it before.
#
# Every patch of a project is applied to the one copy of its source the
# steps build from, but a step's inputs are the patches to the sources it
# reads: a patch to MLIR alone is stage 2's, never stage 1's, whose rebuild
# would give every compile of stage 2 a new compiler.

: "${patch_dir:?tools/patches.sh is sourced with patch_dir set to the directory of the patches}"

patch_projects='llvm chez idris snmalloc simdutf'

# The top directories of llvm-project no step reads: the projects and
# runtimes none of them enables, and utils/, the other build systems'
# files and the documentation's tools.
llvm_unbuilt='bolt cross-project-tests flang flang-rt libclc libsycl lldb llvm-libgcc offload openmp orc-rt polly utils'

# step_source STEP: the project STEP builds from, then the top directories
# of it STEP never reads, a word each; none for a step that builds the
# whole of its project. What a step never reads is named, and everything
# else counts as read, so a directory a new pin starts to read (as LLVM's
# Support reads libc/'s shared headers) makes the step stale when patched,
# never current without its patch. Stage 1 builds clang and lld and the
# LLVM they link (llvm/, the top's cmake/, third-party/, libc/, libunwind's
# headers for lld's Mach-O writer); the runtimes build compiler-rt's
# builtins and the C++ runtimes with LLVM's CMake modules; stage 2 builds
# LLVM, MLIR, clang, lld and clang-tools-extra. The runtimes and stage 2
# record the steps they build with too, so a patch to stage 1's sources
# makes them stale through it.
step_source() {
  case $1 in
    stage1) printf '%s\n' "llvm $llvm_unbuilt mlir clang-tools-extra compiler-rt libcxx libcxxabi runtimes" ;;
    runtimes) printf '%s\n' "llvm $llvm_unbuilt mlir clang clang-tools-extra lld" ;;
    stage2) printf '%s\n' "llvm $llvm_unbuilt mlir clang-tools-extra compiler-rt libcxx libcxxabi runtimes" ;;
    chez | idris | snmalloc | simdutf) printf '%s\n' "$1" ;;
    *) echo "tools/patches.sh: no patched step $1" >&2; return 1 ;;
  esac
}

# patches PROJECT: the project's patch files, in the order they apply.
patches() {
  find "$patch_dir" -mindepth 2 -maxdepth 2 -type f -name "$1.patch" |
    awk -F/ '{ print $(NF - 1) "\t" $0 }' | LC_ALL=C sort -n | cut -f 2-
}

# step_patches STEP: the patches STEP builds with, in the order they apply:
# those of its project that write a path in a top directory STEP reads.
# Each patch's paths are the ones git reads when it applies it (`git apply
# --numstat`, column 3), outside any repository, so no checkout's top or
# subdirectory narrows them: one git a patch, each patch's paths after a
# `patch TAB PATH` line, read in one pass.
step_patches() {
  step_patches_source=$(step_source "$1") || return 1
  set -- $step_patches_source
  step_patches_project=$1
  shift
  step_patches_unread=" $* "
  step_patches_all=$(patches "$step_patches_project") || return 1
  [ -n "$step_patches_all" ] || return 0
  printf '%s\n' "$step_patches_all" | (cd "$patch_dir" && while IFS= read -r step_patches_file; do
      printf 'patch\t%s\n' "$step_patches_file"
      GIT_CEILING_DIRECTORIES=${patch_dir%/*} git apply --numstat "$step_patches_file"
    done) | awk -F'\t' -v unread="$step_patches_unread" '
      function close_patch() {
        if (patch == "") return
        if (!paths) { print "tools/patches.sh: " patch " writes no path" > "/dev/stderr"; bad = 1 }
        else if (read) print patch
      }
      $1 == "patch" && NF == 2 { close_patch(); patch = $2; paths = read = 0; next }
      { paths++; top = $3; sub(/\/.*/, "", top); if (index(unread, " " top " ") == 0) read = 1 }
      END { close_patch(); exit bad }'
}

# patch_lines: one line per patch file read from standard input, `<bug>
# <SHA-256>`, in the order given, every file summed by one run of sha256.
patch_lines() {
  set --
  while IFS= read -r patch_lines_file; do set -- "$@" "$patch_lines_file"; done
  [ $# -gt 0 ] || return 0
  patch_lines_sums=$(sha256 "$@") || return 1
  printf '%s\n' "$patch_lines_sums" | awk '{ bug = substr($0, 67); sub(/\/[^\/]*$/, "", bug); sub(/^.*\//, "", bug); print bug " " substr($1, 1, 64) }'
}

# patch_record STEP: the patches STEP builds with, a `<bug> <SHA-256>` line
# each, in the order they apply; nothing when it builds with none.
patch_record() {
  patch_record_files=$(step_patches "$1") || return 1
  [ -z "$patch_record_files" ] || printf '%s\n' "$patch_record_files" | patch_lines
}

# patch_stamp STEP: the record on one line, as a stamp holds it.
patch_stamp() {
  patch_stamp_record=$(patch_record "$1") || return 1
  printf '%s' "$patch_stamp_record" | tr '\n' ' '
}
