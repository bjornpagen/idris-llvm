// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import { spawnSync } from "node:child_process"
import { cpSync, mkdirSync, mkdtempSync, realpathSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"

export const pkg = resolve(import.meta.dirname, "..")
export const root = process.env.IDRIS_LLVM_ROOT ?? resolve(pkg, "../..")
export const tsc = process.env.TSC ?? join(pkg, "node_modules/.bin/tsc")

export function run(cwd, exe, args, opts = {}) {
  const proc = spawnSync(exe, args, { cwd, timeout: 60_000, encoding: "utf8", ...opts })
  if (proc.error) throw proc.error
  if (proc.status !== 0) throw new Error(`${exe} ${args.join(" ")}\n${proc.stdout}\n${proc.stderr}`)
  return proc.stdout
}

export function isolated(t) {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), "idris2ts-")))
  t.after(() => rmSync(dir, { recursive: true, force: true }))
  return dir
}

export function fixture(t) {
  const dir = isolated(t)
  cpSync(join(import.meta.dirname, "modules"), join(dir, "src"), { recursive: true })
  cpSync(join(root, "tests/wasm-library/Admit.idr"), join(dir, "src/Admit.idr"))
  mkdirSync(join(dir, "node_modules/@idris-llvm"), { recursive: true })
  const installed = join(dir, "node_modules/@idris-llvm/idris2ts")
  for (const file of ["dist", "package.json"]) cpSync(join(pkg, file), join(installed, file), { recursive: true })
  for (const dep of ["effect", "typescript"]) {
    cpSync(realpathSync(join(pkg, "node_modules", dep)), join(dir, "node_modules", dep), { recursive: true })
  }
  writeFileSync(join(dir, "package.json"), JSON.stringify({ type: "module" }))
  const mapper = { package: "@idris-llvm/idris2ts", extensions: [".idr"],
    options: { compilerRoot: root, sourceDir: "src", packages: ["idris-array"] } }
  const config = {
    compilerOptions: {
      module: "nodenext", strict: true, target: "esnext", skipLibCheck: true, noEmit: true,
      exactOptionalPropertyTypes: true, noUncheckedIndexedAccess: true, verbatimModuleSyntax: true
    },
    contentMappers: [mapper], files: ["src/call.ts"]
  }
  writeFileSync(join(dir, "tsconfig.json"), JSON.stringify(config))
  writeFileSync(join(dir, "tsconfig.emit.json"), JSON.stringify({
    extends: "./tsconfig.json",
    compilerOptions: { declaration: true, noEmit: false, rootDir: "src", outDir: "dist", rewriteRelativeImportExtensions: true },
    contentMappers: [{ ...mapper, outputExtensions: { ".idr": ".idr.js" } }]
  }))
  return dir
}

export function build(dir) {
  run(dir, tsc, ["--runExternalCode", "-p", "tsconfig.emit.json"])
  run(dir, process.execPath, [join(pkg, "dist/publish.js"), "build", "src", "dist",
    "-p", "idris-array", "src/Measure.idr", "src/Echo.idr", "src/Admit.idr", "src/Counters.idr", "src/Bytes.idr"])
}
