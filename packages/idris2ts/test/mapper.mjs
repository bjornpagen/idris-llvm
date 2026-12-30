// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import assert from "node:assert/strict"
import { test } from "node:test"
import { appendFileSync, readFileSync, readdirSync, writeFileSync } from "node:fs"
import { join } from "node:path"
import { pathToFileURL } from "node:url"
import { spawn } from "node:child_process"
import { once } from "node:events"
import { fixture, pkg, root, run, tsc } from "./project.mjs"
import { frame, messages } from "../dist/protocol.js"
import { editor, parseSection } from "../dist/contract.js"
import { toolchain } from "../dist/project.js"

const flags = ["--runExternalCode", "-p", "tsconfig.json"]

test("LSP resolves definitions and hovers across Idris edits", { timeout: 60_000 }, async t => {
  const dir = fixture(t)
  const server = spawn(tsc, ["--lsp", "--stdio"], { cwd: dir, stdio: ["pipe", "pipe", "inherit"] })
  const exited = once(server, "exit")
  t.after(() => { if (server.exitCode === null) server.kill() })
  const send = (method, params) => server.stdin.write(frame({ jsonrpc: "2.0", method, params }))
  const replies = messages(server.stdout)
  let id = 0
  async function request(method, params) {
    server.stdin.write(frame({ jsonrpc: "2.0", method, id: ++id, params }))
    for (;;) {
      const { done, value } = await replies.next()
      assert.ok(!done, "language server stopped")
      if (value.method) {
        if (value.id !== undefined) server.stdin.write(frame({ jsonrpc: "2.0", id: value.id, result: null }))
      } else {
        assert.equal(value.id, id); assert.equal(value.error, undefined); return value.result
      }
    }
  }
  const rootUri = pathToFileURL(dir).href
  await request("initialize", { processId: process.pid, rootUri, capabilities: {},
    workspaceFolders: [{ uri: rootUri, name: "example" }], initializationOptions: { runExternalCode: true } })
  send("initialized", {})
  const file = name => join(dir, "src", name), read = name => readFileSync(file(name), "utf8"), uri = name => pathToFileURL(file(name)).href
  const open = (name, languageId, text) => send("textDocument/didOpen", { textDocument: { uri: uri(name), languageId, version: 1, text } })
  const source = read("call.ts"), lines = source.split("\n"), line = lines.findIndex(s => s.includes("api.echo"))
  const textDocument = { uri: uri("call.ts") }, at = { textDocument, position: { line, character: lines[line].lastIndexOf("echo") + 1 } }
  open("call.ts", "typescript", source)
  const lib = read("Lib.idr"), row = lib.split("\n").findIndex(s => s.startsWith("echo :"))
  assert.deepEqual(await request("textDocument/definition", at),
    [{ uri: uri("Lib.idr"), range: { start: { line: row, character: 0 }, end: { line: row, character: 4 } } }])
  const hover = async () => (await request("textDocument/hover", at)).contents.value
  assert.match(await hover(), /Effect\.Effect<string, never, never>/)
  open("Lib.idr", "idris", lib.replace("echo : String -> String", "echo : Bits16 -> Bits16"))
  assert.match(await hover(), /Effect\.Effect<number, never, never>/)
  assert.ok((await request("textDocument/diagnostic", { textDocument })).items.some(d => d.code === 2345 && d.range.start.line === line))
  await request("shutdown"); server.stdin.end(); assert.equal((await exited)[0], 0)
})

test("IDRC validation, tsc emit and mapper protocol", t => {
  const dir = fixture(t), src = join(dir, "src")
  const tools = toolchain(root, src, [])
  const bytes = run(tools.source, tools.checker, ["--interface", ...tools.args, join(src, "Admit.idr")],
    { env: tools.env, input: readFileSync(join(src, "Admit.idr")), encoding: null })
  const { release } = editor(bytes), api = parseSection(release.slice().buffer)
  assert.equal(api.module, "Admit"); assert.equal(api.operations[0].failure, "String")
  assert.throws(() => editor(release))
  for (let i = 0; i < bytes.length; i++) assert.throws(() => editor(bytes.subarray(0, i)))
  assert.throws(() => editor(Buffer.concat([bytes, Buffer.of(0)])))
  for (const len of [[0x85, 0], [0xff, 0xff, 0xff, 0xff, 0x10]])
    assert.throws(() => editor(Buffer.concat([bytes.subarray(0, 6), Buffer.from(len), bytes.subarray(7)])), /u32/)

  const before = readdirSync(src, { recursive: true })
  run(dir, tsc, flags)
  assert.deepEqual(readdirSync(src, { recursive: true }), before)
  run(dir, tsc, ["--runExternalCode", "-p", "tsconfig.emit.json"])
  for (const stem of ["Lib", "Admit"])
    assert.match(readFileSync(join(dir, "dist", stem + ".idr.d.ts"), "utf8"), /ContractHash = "[a-f0-9]{64}"/)
  assert.match(readFileSync(join(dir, "dist/call.js"), "utf8"), /Lib\.idr\.js/)

  const rpc = (encoding, actions) => {
    const input = [["initialize", { positionEncodings: [encoding] }], ...actions]
      .map(([method, params], id) => frame({ jsonrpc: "2.0", id, method, params })).join("")
    const msgs = run(dir, process.execPath, [join(pkg, "dist/mapper.js")], { input })
      .split(/Content-Length: \d+\r\n\r\n/).slice(1).map(s => JSON.parse(s))
    assert.equal(msgs.length, actions.length + 1)
    for (const m of msgs) assert.ok(!m.error, m.error?.message)
    assert.equal(msgs[0].result.positionEncoding, encoding)
    return msgs.slice(1).map(m => m.result)
  }
  const p = { projectHandle: "w" }
  const open = ["openProject", { ...p, configFileName: join(dir, "tsconfig.json"), options: { sourceDir: "src", compilerRoot: root, packages: ["idris-array"] } }]
  const tx = (file, content) => ["transform", { ...p, fileName: join(src, file), content }]
  const close = ["closeProject", p]

  const lib = readFileSync(join(src, "Lib.idr"), "utf8").replace("NUL", "NUL 🍐")
  const changed = lib.replace("echo : String -> String", "echo : Bits16 -> Bits16")
  const bad = changed.replace("echo text = text", 'echo text = "oops"')
  for (const enc of ["utf-8", "utf-16"]) {
    const [, first, second, err, , , reopened] = rpc(enc, [open, tx("Lib.idr", lib), tx("Lib.idr", changed), tx("Lib.idr", bad), close, open, tx("Lib.idr", lib), close])
    assert.equal(first.diagnostics, undefined)
    assert.match(first.text, /readonly echo: \(arg0: string\) => Effect\.Effect<string, never, never>/)
    assert.match(second.text, /readonly echo: \(arg0: number\) => Effect\.Effect<number, never, never>/)
    assert.doesNotMatch(err.text, /\becho\b/)
    assert.ok(err.diagnostics[0].messageText)
    assert.equal(reopened.text, first.text)
    const bytesSrc = enc === "utf-8" ? Buffer.from(lib) : lib, virt = enc === "utf-8" ? Buffer.from(first.text) : first.text
    assert.deepEqual(first.mappings.find(([at, n]) => virt.slice(at, at + n).toString() === "echo")?.slice(2), [bytesSrc.indexOf("echo :"), 4, 0])
  }

  const useSrc = "module Use\nimport Lib\nexport\nuse : String -> String\nuse = echo\n"
  writeFileSync(join(src, "Use.idr"), useSrc)
  const [cfg, good, , depErr] = rpc("utf-8", [open, tx("Use.idr", useSrc), tx("Lib.idr", lib.replace("echo : String -> String", "echo : Bits32 -> Bits32")), tx("Use.idr", useSrc), close])
  assert.match(good.text, /Effect\.Effect<string, never, never>/)
  assert.match(depErr.diagnostics[0].messageText, /dependency/)
  writeFileSync(join(src, "Lib.idr"), lib.replace("echo : String -> String", "echo : Bits32 -> Bits32"))
  const [next, broken] = rpc("utf-8", [open, tx("Use.idr", useSrc), close])
  assert.notEqual(next.configIdentity, cfg.configIdentity)
  assert.ok(broken.diagnostics[0].messageText)

  appendFileSync(join(src, "call.ts"), "\nexport const mistake = echo(5)\n")
  assert.throws(() => run(dir, tsc, flags), /call\.ts.*TS2345/)
})
