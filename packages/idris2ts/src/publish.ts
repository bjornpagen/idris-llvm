#!/usr/bin/env node
// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import { execFileSync } from "node:child_process"
import { existsSync, mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs"
import { dirname, isAbsolute, join, relative, resolve, sep } from "node:path"
import { codecs, parseSection, section } from "./contract.js"
import { sha256, toolchain } from "./project.js"

const args = process.argv.slice(2)
if (args[0] !== "build" || !args[1] || !args[2])
  throw new Error("Usage: idris2ts build <sourceDir> <outDir> [-p package] <file.idr> [...]")
const source = resolve(args[1]), out = resolve(args[2]), paths = args.slice(3), packages: string[] = []
while (paths[0] === "-p" && paths[1]) { packages.push(paths[1]); paths.splice(0, 2) }
if (!paths.length) throw new Error("Specify an Idris source file")
const tools = toolchain(undefined, source, packages)

for (const path of paths) {
  const file = resolve(path), name = relative(source, file)
  if (!file.endsWith(".idr") || name.startsWith(".." + sep) || isAbsolute(name))
    throw new Error(`${file}: expected an .idr file under ${source}`)
  const stem = join(out, name)
  mkdirSync(dirname(stem), { recursive: true })
  const tmp = mkdtempSync(join(dirname(stem), ".idris2ts-"))
  try {
    const wasm = join(tmp, "module.idr.wasm")
    execFileSync(tools.checker, ["--library", "--target", "wasm64-unknown-unknown", ...tools.args, file, "-o", wasm],
      { cwd: source, env: tools.env, stdio: "inherit" })
    const image = readFileSync(wasm), bytes = section(new WebAssembly.Module(image))
    codecs(parseSection(bytes))
    const digest = sha256(new Uint8Array(bytes)), declaration = stem + ".d.ts"
    if (existsSync(declaration) && !readFileSync(declaration, "utf8").includes(`export type ContractHash = "${digest}"`))
      throw new Error(`${file}: mismatched declaration. Rebuild TypeScript and Wasm from the same source.`)
    writeFileSync(join(tmp, "entry.js"),
      `import { load } from "@idris-llvm/idris2ts"\nexport default load(import.meta.url, "${sha256(image)}", "${digest}")\n`)
    renameSync(wasm, stem + ".wasm")
    renameSync(join(tmp, "entry.js"), stem + ".js")
  } finally {
    rmSync(tmp, { recursive: true, force: true })
  }
}
