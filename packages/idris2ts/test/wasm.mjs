// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import assert from "node:assert/strict"
import { test } from "node:test"
import { mkdirSync, readFileSync, writeFileSync } from "node:fs"
import { join } from "node:path"
import { pathToFileURL } from "node:url"
import * as Effect from "effect/Effect"
import * as Fiber from "effect/Fiber"
import { load } from "@idris-llvm/idris2ts"
import { loader } from "../dist/host.js"
import { createHash } from "node:crypto"
import { register } from "@idris-llvm/idris2ts/register"
import { build, fixture, isolated, pkg, run, tsc } from "./project.mjs"

test("source and clean distribution use the same scoped operations", async t => {
  const dir = fixture(t)
  const src = join(dir, "src")
  const dist = join(dir, "dist")
  build(dir)

  const hooks = register(src, dist)
  try {
    const source = await import(pathToFileURL(join(src, "call.ts")))
    assert.equal(await Effect.runPromise(source.measure), 4295032856n)
    assert.equal(await Effect.runPromise(source.echo("👋")), "👋")
    assert.equal(await Effect.runPromise(source.admit("bot", "bot")), "bot")
    assert.equal(await Effect.runPromise(Effect.flip(source.admit("bot", "admin"))), "bot")
    assert.deepEqual(await Effect.runPromise(source.counters), [43n, 40n, 42, "ready!"])
    const packed = Uint8Array.of(42, 0, 1, 0, 255).subarray(1)
    assert.equal(await Effect.runPromise(source.firstWord(packed)), 0xff000100)
    for (let n = 0; n < 4; ++n) {
      assert.equal(await Effect.runPromise(Effect.flip(source.firstWord(packed.subarray(0, n)))), "truncated")
    }
  } finally {
    hooks.deregister()
  }

  const url = pathToFileURL(join(dist, "Echo.idr.js")).href
  const { default: Echo } = await import(url)
  const bytes = readFileSync(join(dist, "Echo.idr.wasm"))
  const module = new WebAssembly.Module(bytes)
  const [section] = WebAssembly.Module.customSections(module, "idris2ts")
  const imageHash = createHash("sha256").update(bytes).digest("hex")
  const contractHash = createHash("sha256").update(new Uint8Array(section)).digest("hex")
  let reads = 0
  const from = loader(async () => {
    if (++reads === 1) throw new Error("first read failed")
    return bytes
  })
  const cached = from(url, imageHash, contractHash)
  const echo = library => Effect.runPromise(Effect.scoped(Effect.flatMap(library.open, api => api.echo("✓"))))
  assert.equal(reads, 0)
  await assert.rejects(echo(cached), { _tag: "ModuleLoadError", detail: "Error: first read failed" })
  assert.equal(await echo(cached), "✓")
  assert.equal(await echo(cached), "✓")
  assert.equal(await echo(load(url, imageHash, contractHash)), "✓")
  await assert.rejects(echo(from(module, imageHash, contractHash)), { _tag: "ModuleLoadError" })
  assert.equal(reads, 2)
  const bad = "0".repeat(64)
  await assert.rejects(echo(load(url, bad, contractHash)),
    { _tag: "ModuleLoadError", detail: "Error: Idris Wasm image mismatch" })
  await assert.rejects(echo(load(url, imageHash, bad)),
    { _tag: "ModuleLoadError", detail: "Error: Idris export contract mismatch" })
  const delayed = await Effect.runPromise(Effect.scoped(Effect.gen(function* () {
    const a = yield* Echo.open
    const b = yield* Echo.open
    const replay = a.echo("\ufeffUnicode\0👋")
    const retained = yield* replay
    for (const text of ["", "x", "λ".repeat(180_000), "x".repeat(500_000)]) {
      assert.equal(yield* a.echo(text), text)
      assert.equal(yield* b.echo(text), text)
    }
    assert.equal(yield* replay, retained)
    assert.equal(retained, "\ufeffUnicode\0👋")
    return replay
  })))
  await assert.rejects(Effect.runPromise(delayed), /closed/)

  const started = Promise.withResolvers()
  const fiber = Effect.runFork(Effect.scoped(Effect.gen(function* () {
    const api = yield* Echo.open
    started.resolve(api.echo("after interruption"))
    return yield* Effect.never
  })))
  const retained = await started.promise
  await Effect.runPromise(Fiber.interrupt(fiber))
  await assert.rejects(Effect.runPromise(retained), /closed/)

  const declaration = join(dist, "Echo.idr.d.ts")
  const correct = readFileSync(declaration, "utf8")
  writeFileSync(declaration, readFileSync(join(dist, "Measure.idr.d.ts")))
  assert.throws(() => run(dir, process.execPath, [join(pkg, "dist/publish.js"), "build", "src", "dist",
    "-p", "idris-array", "src/Echo.idr"]), /mismatched declaration/)
  assert.deepEqual(readFileSync(join(dist, "Echo.idr.wasm")), bytes)
  writeFileSync(declaration, correct)
  writeFileSync(join(dir, "package.json"), JSON.stringify({
    type: "module", name: "example-operations", version: "1.0.0", files: ["dist"],
    exports: "./dist/call.js",
    peerDependencies: { effect: "4.0.0-rc.118 || 4.1.7", "@idris-llvm/idris2ts": "0.1.0" }
  }))
  const consumer = isolated(t)
  const archives = join(consumer, "tgz")
  mkdirSync(archives)
  for (const cwd of [dir, pkg]) run(cwd, "pnpm", ["pack", "--pack-destination", archives])
  writeFileSync(join(consumer, "package.json"), JSON.stringify({
    type: "module", dependencies: {
      effect: process.env.EFFECT_VERSION ?? "4.0.0-rc.118",
      "example-operations": "file:tgz/example-operations-1.0.0.tgz",
      "@idris-llvm/idris2ts": "file:tgz/idris-llvm-idris2ts-0.1.0.tgz"
    }
  }))
  run(consumer, "pnpm", ["install", "--offline", "--ignore-scripts"])
  writeFileSync(join(consumer, "main.ts"), `
    import * as Effect from "effect/Effect"
    import { measure, echo, admit } from "example-operations"
    const result: bigint = await Effect.runPromise(measure)
    if (result !== 4295032856n) throw new Error("incorrect sum")
    if (await Effect.runPromise(echo("λ")) !== "λ") throw new Error("incorrect text")
    if (await Effect.runPromise(Effect.flip(admit("bot", "other"))) !== "bot") throw new Error("missing refusal")
  `)
  run(consumer, tsc, ["--noEmit", "--strict", "--skipLibCheck", "--module", "nodenext",
    "--target", "esnext", "main.ts"])
  run(consumer, process.execPath, ["main.ts"])
})
