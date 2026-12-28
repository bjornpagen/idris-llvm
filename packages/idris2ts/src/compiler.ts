// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import { readFileSync, realpathSync } from "node:fs"
import { delimiter, join, resolve } from "node:path"

export const defaultRoot = () => process.env["IDRIS_LLVM_ROOT"] ?? resolve(import.meta.dirname, "../../..")

function publishedCompiler(root: string) {
  const store = join(root, "build/hosted")
  const name = readFileSync(join(store, "current.run"), "utf8").trim()
  if (!/^run\.[A-Za-z0-9]{8}$/.test(name)) throw new Error("Invalid hosted compiler selection")
  return join(store, name)
}

export function toolchain(root: string, source: string, packages: readonly string[]) {
  const hosted = realpathSync(process.env["IDRIS_LLVM_HOSTED"] || publishedCompiler(root))
  const checker = join(hosted, "exec/idris-llvm")
  const args = ["--source-dir", source, "--prefix", join(hosted, "prefix"),
    ...packages.flatMap(p => ["-p", p])]
  const env = {
    ...process.env, IDRIS_LLVM_ROOT: root,
    IDRIS_LLVM_HOSTED: hosted, IDRIS_LLVM_RUNTIME_DIR: join(hosted, "runtime"),
    PATH: join(root, ".toolchain/chez/bin") + delimiter + process.env["PATH"]
  }
  return { source, checker, args, env }
}
