// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import assert from "node:assert/strict"
import { test } from "node:test"
import { createHash } from "node:crypto"
import { mkdirSync, readFileSync, realpathSync, writeFileSync } from "node:fs"
import { join } from "node:path"
import { pathToFileURL } from "node:url"
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import { load } from "@idris-llvm/idris2ts"
import { loader } from "../dist/browser.js"
import { register } from "@idris-llvm/idris2ts/register"
import { build, fixture, isolated, pkg, run, tsc } from "./project.mjs"

test("source, Wasm loader, scope lifetime and offline consumer", async t => {
  const dir = fixture(t), src = join(dir, "src"), dist = join(dir, "dist")
  build(dir)

  const hooks = register(src, dist)
  try {
    const s = await import(pathToFileURL(join(src, "call.ts")))
    assert.equal(await Effect.runPromise(s.measure), 4295032856n)
    assert.equal(await Effect.runPromise(s.echo("👋")), "👋")
    assert.equal(await Effect.runPromise(s.admit("bot", "bot")), "bot")
    assert.equal(await Effect.runPromise(Effect.flip(s.admit("bot", "admin"))), "bot")
    assert.deepEqual(await Effect.runPromise(s.counters), [43n, 40n, 42, "ready!"])
    const packed = Uint8Array.of(42, 0, 1, 0, 255).subarray(1)
    assert.equal(await Effect.runPromise(s.firstWord(packed)), 0xff000100)
    for (let n = 0; n < 4; ++n)
      assert.equal(await Effect.runPromise(Effect.flip(s.firstWord(packed.subarray(0, n)))), "truncated")
  } finally { hooks.deregister() }

  const url = pathToFileURL(join(dist, "Lib.idr.js")).href, { default: Lib } = await import(url)
  const bytes = readFileSync(join(dist, "Lib.idr.wasm")), module = new WebAssembly.Module(bytes)
  const [section] = WebAssembly.Module.customSections(module, "idris2ts")
  const hash = b => createHash("sha256").update(b).digest("hex")
  const imageHash = hash(bytes), contractHash = hash(new Uint8Array(section)), bad = "0".repeat(64)
  let reads = 0
  const from = loader(async () => { if (++reads === 1) throw new Error("first read failed"); return bytes })
  const cached = from(url, imageHash, contractHash)
  const echo = lib => Effect.runPromise(Effect.scoped(Effect.flatMap(lib.open, api => api.echo("✓"))))
  assert.equal(reads, 0)
  await assert.rejects(echo(cached), { _tag: "ModuleLoadError", detail: "Error: first read failed" })
  assert.equal(await echo(cached), "✓")
  assert.equal(await echo(cached), "✓")
  assert.equal(await echo(load(url, imageHash, contractHash)), "✓")
  for (const [lib, detail] of [
    [from(module, imageHash, contractHash), undefined],
    [load(url, bad, contractHash), "Error: Idris Wasm image mismatch"],
    [load(url, imageHash, bad), "Error: Idris export contract mismatch"]
  ]) await assert.rejects(echo(lib), detail ? { _tag: "ModuleLoadError", detail } : { _tag: "ModuleLoadError" })
  assert.equal(reads, 2)

  const delayed = await Effect.runPromise(Effect.scoped(Effect.gen(function* () {
    const a = yield* Lib.open, b = yield* Lib.open, replay = a.echo("\ufeffUnicode\0👋"), retained = yield* replay
    for (const text of ["", "x", "λ".repeat(180_000), "x".repeat(500_000)]) {
      assert.equal(yield* a.echo(text), text); assert.equal(yield* b.echo(text), text)
    }
    assert.equal(yield* replay, retained); assert.equal(retained, "\ufeffUnicode\0👋")
    return replay
  })))
  await assert.rejects(Effect.runPromise(delayed), /closed/)

  const started = Promise.withResolvers()
  const fiber = Effect.runFork(Effect.scoped(Effect.gen(function* () {
    started.resolve((yield* Lib.open).echo("after interruption"))
    return yield* Effect.never
  })))
  const retained = await started.promise
  await Effect.runPromise(Fiber.interrupt(fiber))
  await assert.rejects(Effect.runPromise(retained), /closed/)

  const decl = join(dist, "Lib.idr.d.ts"), correct = readFileSync(decl, "utf8")
  writeFileSync(decl, readFileSync(join(dist, "Admit.idr.d.ts")))
  assert.throws(() => run(dir, process.execPath, [join(pkg, "dist/publish.js"), "build", "src", "dist", "-p", "idris-array", "src/Lib.idr"]), /mismatched declaration/)
  assert.deepEqual(readFileSync(join(dist, "Lib.idr.wasm")), bytes)
  writeFileSync(decl, correct)

  writeFileSync(join(dir, "package.json"), JSON.stringify({
    type: "module", name: "example-operations", version: "1.0.0", files: ["dist"], exports: "./dist/call.js",
    peerDependencies: { effect: "4.0.0-rc.118 || 4.1.7", "@idris-llvm/idris2ts": "0.1.0" }
  }))
  const consumer = isolated(t), archives = join(consumer, "tgz")
  mkdirSync(archives)
  const effectDir = realpathSync(join(pkg, "node_modules/effect"))
  const effectVer = JSON.parse(readFileSync(join(effectDir, "package.json"), "utf8")).version
  for (const cwd of process.env.EFFECT_VERSION ? [dir, pkg] : [dir, pkg, effectDir])
    run(cwd, "pnpm", ["pack", "--pack-destination", archives])
  writeFileSync(join(consumer, "package.json"), JSON.stringify({
    type: "module", dependencies: {
      effect: process.env.EFFECT_VERSION ?? `file:tgz/effect-${effectVer}.tgz`,
      "example-operations": "file:tgz/example-operations-1.0.0.tgz",
      "@idris-llvm/idris2ts": "file:tgz/idris-llvm-idris2ts-0.1.0.tgz"
    }
  }))
  run(consumer, "pnpm", ["install", "--offline", "--ignore-scripts"])
  writeFileSync(join(consumer, "main.ts"), `import * as Effect from "effect/Effect"\nimport { measure, echo, admit } from "example-operations"\nif (await Effect.runPromise(measure) !== 4295032856n || await Effect.runPromise(echo("λ")) !== "λ" || await Effect.runPromise(Effect.flip(admit("bot", "other"))) !== "bot") throw new Error("mismatch")\n`)
  run(consumer, tsc, ["--noEmit", "--strict", "--skipLibCheck", "--module", "nodenext", "--target", "esnext", "main.ts"])
  run(consumer, process.execPath, ["main.ts"])
})
