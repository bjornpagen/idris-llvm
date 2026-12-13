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

function entry(path: string, stem: string) {
  const module = new WebAssembly.Module(readFileSync(path))
  const bytes = section(module)
  codecs(parseSection(bytes))
  const digest = createHash("sha256").update(new Uint8Array(bytes)).digest("hex")
  const declaration = stem + ".d.ts"
  if (existsSync(declaration) &&
      !readFileSync(declaration, "utf8").includes(`export type ContractHash = "${digest}"`))
    throw new Error(`${path}: mismatched declaration. Rebuild TypeScript and Wasm from the same source.`)
  return `import { load } from "@idris-llvm/idris2ts"\nexport default load(import.meta.url, "${digest}")\n`
}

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
      const uir = join(tmp, "module.uir")
      const wasm = join(tmp, "module.idr.wasm")
      execFileSync(tools.checker, ["--library", ...target, ...tools.args, file, "-o", uir], exec)
      execFileSync(tools.backend, [...target, uir, "-o", wasm], exec)
      writeFileSync(join(tmp, "entry.js"), entry(wasm, stem))
      renameSync(wasm, stem + ".wasm")
      renameSync(join(tmp, "entry.js"), stem + ".js")
    } finally {
      rmSync(tmp, { recursive: true, force: true })
    }
  }
}

const paths = process.argv.slice(2)
if (paths[0] === "inspect" && paths[1] && paths[2] && paths[3] && paths[4]) {
  const { declaration, reflect } = await import("./semantic.js")
  process.stdout.write(declaration(await reflect(resolve(paths[1]), resolve(paths[2]), paths[3], paths.slice(4))))
} else if (paths[0] === "build" && paths[1] && paths[2]) {
  build(resolve(paths[1]), resolve(paths[2]), paths.slice(3))
} else if (paths.length && paths.every(path => path.endsWith(".idr.wasm"))) {
  for (const path of paths) {
    const stem = path.slice(0, -5)
    writeFileSync(stem + ".js", entry(path, stem))
  }
} else {
  throw new Error("Usage: idris2ts build <sourceDir> <outDir> [-p package] <file.idr> [...] or idris2ts <file.idr.wasm> [...] or idris2ts inspect <tsconfig> <file.ts> <Module> <export> [...]")
}
