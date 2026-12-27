#!/usr/bin/env node
// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import { execFileSync } from "node:child_process"
import { createHash } from "node:crypto"
import { readFileSync, writeFileSync, existsSync, mkdirSync, mkdtempSync, rmSync, renameSync } from "node:fs"
import { dirname, isAbsolute, join, relative, resolve, sep } from "node:path"
import { defaultRoot, toolchain } from "./compiler.js"
import { parseSection, section } from "./contract.js"
import { codecs } from "./wire.js"

const sha256 = (bytes: Uint8Array) => createHash("sha256").update(bytes).digest("hex")

function build(source: string, out: string, paths: string[]) {
  const packages = []
  while (paths[0] === "-p" && paths[1]) {
    packages.push(paths[1])
    paths.splice(0, 2)
  }
  if (!paths.length) throw new Error("Specify an Idris source file")
  const tools = toolchain(resolve(defaultRoot()), source, packages)
  const exec = { cwd: source, env: tools.env, stdio: "inherit" } as const
  const target = ["--target", "wasm64-unknown-unknown"]
  for (const path of paths) {
    const file = resolve(path)
    const name = relative(source, file)
    if (!file.endsWith(".idr") || name.startsWith(".." + sep) || isAbsolute(name))
      throw new Error(`${file}: expected an .idr file under ${source}`)
    const stem = join(out, name)
    mkdirSync(dirname(stem), { recursive: true })
    const tmp = mkdtempSync(join(dirname(stem), ".idris2ts-"))
    try {
      const wasm = join(tmp, "module.idr.wasm")
      execFileSync(tools.checker, ["--library", ...target, ...tools.args, file, "-o", wasm], exec)
      const image = readFileSync(wasm)
      const bytes = section(new WebAssembly.Module(image))
      codecs(parseSection(bytes))
      const digest = sha256(new Uint8Array(bytes))
      const declaration = stem + ".d.ts"
      if (existsSync(declaration) &&
          !readFileSync(declaration, "utf8").includes(`export type ContractHash = "${digest}"`))
        throw new Error(`${file}: mismatched declaration. Rebuild TypeScript and Wasm from the same source.`)
      writeFileSync(join(tmp, "entry.js"),
        `import { load } from "@idris-llvm/idris2ts"\nexport default load(import.meta.url, "${sha256(image)}", "${digest}")\n`)
      writeFileSync(join(tmp, "entry.wasm"), image)
      renameSync(join(tmp, "entry.wasm"), stem + ".wasm")
      renameSync(join(tmp, "entry.js"), stem + ".js")
    } finally {
      rmSync(tmp, { recursive: true, force: true })
    }
  }
}

const paths = process.argv.slice(2)
if (paths[0] !== "build" || !paths[1] || !paths[2])
  throw new Error("Usage: idris2ts build <sourceDir> <outDir> [-p package] <file.idr> [...]")
build(resolve(paths[1]), resolve(paths[2]), paths.slice(3))
