// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import { delimiter, join, resolve } from "node:path"

export const defaultRoot = () => process.env["IDRIS_LLVM_ROOT"] ?? resolve(import.meta.dirname, "../../..")

export function toolchain(root: string, source: string, packages: readonly string[]) {
  const checker = join(root, "compiler/front/build/exec/idris-llvm-front")
  const backend = join(root, "compiler/uop/build/exec/idris-llvm")
  const args = ["--source-dir", source, "--prefix", join(root, "build/idris2"),
    ...packages.flatMap(p => ["-p", p])]
  const env = {
    ...process.env, IDRIS_LLVM_ROOT: root,
    PATH: join(root, ".toolchain/chez/bin") + delimiter + process.env["PATH"]
  }
  return { source, checker, backend, args, env }
}
