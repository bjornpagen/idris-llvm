// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import assert from "node:assert/strict"
import { execFile } from "node:child_process"
import { readFileSync } from "node:fs"
import { createServer } from "node:http"
import { join } from "node:path"
import { test } from "node:test"
import { promisify } from "node:util"
import { build, fixture, isolated, pkg } from "./project.mjs"

test("browser ESM imports the package and fetches its own Wasm", async t => {
  const chromium = process.env.CHROMIUM
  assert.ok(chromium, "Set CHROMIUM to the headless browser executable")
  const dir = fixture(t); build(dir)
  const roots = new Map([["app", join(dir, "dist")], ["host", join(pkg, "dist")], ["effect", join(pkg, "node_modules/effect/dist")]])
  const server = createServer((req, res) => {
    // Keep the load event pending until the Wasm calls finish and the DOM can be read.
    if (req.url === "/") return res.writeHead(200, { "Content-Type": "text/html; charset=utf-8" })
      .end(`<!DOCTYPE html><body><script type="importmap">{"imports":{"effect/Effect":"/effect/Effect.js","@idris-llvm/idris2ts":"/host/browser.js"}}</script><script type="module">import * as Effect from "effect/Effect";import { measure, echo } from "/app/call.js";document.open().write("<!DOCTYPE html><body>");try{document.body.textContent=String(await Effect.runPromise(measure))+await Effect.runPromise(echo("🎂"))}finally{document.close()}</script></body>`)
    const [, key, ...parts] = req.url.split("/"), root = roots.get(key)
    if (!root || !parts.every(p => /^[A-Za-z0-9_-]+(\.[A-Za-z0-9_-]+)*$/.test(p))) return res.writeHead(404).end()
    try {
      res.setHeader("Content-Type", req.url.endsWith(".wasm") ? "application/wasm" : "text/javascript")
      res.end(readFileSync(join(root, ...parts)))
    } catch { res.writeHead(404).end() }
  })
  t.after(() => server.close())
  await new Promise(done => server.listen(0, "127.0.0.1", done))
  const { stdout } = await promisify(execFile)(chromium, [
    "--headless", "--disable-gpu", "--disable-background-networking", "--no-first-run", "--no-default-browser-check",
    "--user-data-dir=" + isolated(t), "--use-mock-keychain", "--dump-dom",
    "http://127.0.0.1:" + server.address().port
  ], { timeout: 30_000 })
  assert.match(stdout, /<body>4295032856🎂<\/body>/)
})
