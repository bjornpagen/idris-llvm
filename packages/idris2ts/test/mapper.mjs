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
import { toolchain } from "../dist/compiler.js"

const flags = ["--runExternalCode", "-p", "tsconfig.json"]

test("the TypeScript language server resolves definitions and hovers through an Idris edit", { timeout: 60_000 }, async t => {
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
        if (value.id !== undefined)
          server.stdin.write(frame({ jsonrpc: "2.0", id: value.id, result: null }))
      } else {
        assert.equal(value.id, id)
        assert.equal(value.error, undefined)
        return value.result
      }
    }
  }
  const rootUri = pathToFileURL(dir).href
  await request("initialize", { processId: process.pid, rootUri, capabilities: {},
    workspaceFolders: [{ uri: rootUri, name: "example" }], initializationOptions: { runExternalCode: true } })
  send("initialized", {})
  const file = name => join(dir, "src", name)
  const read = name => readFileSync(file(name), "utf8")
  const uri = name => pathToFileURL(file(name)).href
  const open = (name, languageId, text) => send("textDocument/didOpen", {
    textDocument: { uri: uri(name), languageId, version: 1, text }
  })
  const source = read("call.ts")
  open("call.ts", "typescript", source)
  const lines = source.split("\n")
  const line = lines.findIndex(s => s.includes("api.echo"))
  const textDocument = { uri: uri("call.ts") }
  const at = { textDocument, position: { line, character: lines[line].indexOf("echo") + 1 } }
  const definition = await request("textDocument/definition", at)
  const echo = read("Echo.idr")
  const row = echo.split("\n").findIndex(s => s.startsWith("echo :"))
  assert.deepEqual(definition, [{ uri: uri("Echo.idr"), range: {
    start: { line: row, character: 0 }, end: { line: row, character: 4 }
  } }])
  const hover = async () => (await request("textDocument/hover", at)).contents.value
  assert.match(await hover(), /Effect\.Effect<string, never, never>/)
  open("Echo.idr", "idris", echo.replaceAll("String", "Bits16"))
  assert.match(await hover(), /Effect\.Effect<number, never, never>/)
  const { items } = await request("textDocument/diagnostic", { textDocument })
  assert.ok(items.some(d => d.code === 2345 && d.range.start.line === line))
  await request("shutdown")
  server.stdin.end()
  assert.equal((await exited)[0], 0)
})
test("IDRC rejects malformed boundaries without guessing the product", t => {
  const dir = fixture(t)
  const tools = toolchain(root, join(dir, "src"), [])
  const file = join(dir, "src/Admit.idr")
  const bytes = run(tools.source, tools.checker, ["--interface", ...tools.args, file],
    { env: tools.env, input: readFileSync(file), encoding: null })
  const { release } = editor(bytes)
  const api = parseSection(release.slice().buffer)
  assert.equal(api.module, "Admit")
  assert.equal(api.operations[0].failure, "String")
  assert.throws(() => editor(release))
  for (let i = 0; i < bytes.length; i++) assert.throws(() => editor(bytes.subarray(0, i)))
  assert.throws(() => editor(Buffer.concat([bytes, Buffer.of(0)])))
  for (const length of [[0x85, 0], [0xff, 0xff, 0xff, 0xff, 0x10]])
    assert.throws(() => editor(Buffer.concat([bytes.subarray(0, 6), Buffer.from(length), bytes.subarray(7)])), /u32/)
})

test("real .idr imports require a scope, infer exact effects and reject bad calls", t => {
  const dir = fixture(t)
  const source = join(dir, "src")
  const before = readdirSync(source, { recursive: true })
  run(dir, tsc, flags)
  assert.deepEqual(readdirSync(source, { recursive: true }), before)
  run(dir, tsc, ["--runExternalCode", "-p", "tsconfig.emit.json"])
  for (const stem of ["Measure", "Echo"]) {
    const declaration = readFileSync(join(dir, "dist", stem + ".idr.d.ts"), "utf8")
    assert.match(declaration, /ContractHash = "[a-f0-9]{64}"/)
  }
  assert.match(readFileSync(join(dir, "dist/call.js"), "utf8"), /Measure\.idr\.js/)
  appendFileSync(join(dir, "src/call.ts"), "\nexport const mistake = echo(5)\n")
  assert.throws(() => run(dir, tsc, flags), /call.ts.*TS2345/)
})

function exercise(dir, encoding, actions) {
  const init = ["initialize", { positionEncodings: [encoding] }]
  const input = [init, ...actions].map(([method, params], id) => {
    const body = JSON.stringify({ jsonrpc: "2.0", id, method, params })
    return `Content-Length: ${Buffer.byteLength(body)}\r\n\r\n${body}`
  }).join("")
  const data = run(dir, process.execPath, [join(pkg, "dist/mapper.js")], { input })
  const messages = data.split(/Content-Length: \d+\r\n\r\n/).slice(1).map(s => JSON.parse(s))
  assert.equal(messages.length, actions.length + 1)
  for (const m of messages) assert.ok(!m.error, m.error?.message)
  assert.equal(messages[0].result.positionEncoding, encoding)
  return messages.slice(1).map(m => m.result)
}

function session(dir, projectHandle = "workspace") {
  const params = { projectHandle }
  return {
    open: ["openProject", {
      ...params, configFileName: join(dir, "tsconfig.json"), compilerOptions: {},
      options: { sourceDir: "src", compilerRoot: root }
    }],
    transform: (file, content) => ["transform", { ...params, fileName: join(dir, "src", file), content }],
    close: ["closeProject", params]
  }
}

test("unsaved buffers control the interface and a failing edit drops stale declarations", t => {
  const dir = fixture(t)
  const { open, transform, close } = session(dir)
  const source = readFileSync(join(dir, "src/Echo.idr"), "utf8").replace("NUL", "NUL 🍐")
  const changed = source.replaceAll("String", "Bits16")
  const bad = changed.replace("= text", '= "oops"')
  for (const encoding of ["utf-8", "utf-16"]) {
    const [, first, second, error, , , reopened] = exercise(dir, encoding, [
      open, ...[source, changed, bad].map(s => transform("Echo.idr", s)), close,
      open, transform("Echo.idr", source), close
    ])
    assert.equal(first.diagnostics, undefined, JSON.stringify(first.diagnostics))
    assert.match(first.text, /Effect\.Effect<string, never, never>/)
    assert.match(second.text, /Effect\.Effect<number, never, never>/)
    assert.doesNotMatch(error.text, /\becho\b/)
    assert.ok(error.diagnostics[0].messageText)
    assert.equal(reopened.text, first.text)
    const bytes = encoding === "utf-8" ? Buffer.from(source) : source
    const start = bytes.indexOf("echo :")
    const virtual = encoding === "utf-8" ? Buffer.from(first.text) : first.text
    const definition = first.mappings.find(([at, n]) => virtual.slice(at, at + n).toString() === "echo")
    assert.deepEqual(definition?.slice(2), [start, 4, 0])
  }
})

test("saved dependencies invalidate the interface and observed dirty imports are refused", t => {
  const dir = fixture(t)
  const { open, transform, close } = session(dir)
  const dep = readFileSync(join(dir, "src/Echo.idr"), "utf8")
  const source = `module Use\nimport Echo\nexport\nuse : String -> String\nuse = echo\n`
  const use = transform("Use.idr", source)
  writeFileSync(join(dir, "src/Use.idr"), source)
  const [config, good, , failed] = exercise(dir, "utf-8", [
    open, use, transform("Echo.idr", dep.replaceAll("String", "Bits32")), use, close
  ])
  assert.match(good.text, /Effect\.Effect<string, never, never>/)
  assert.match(failed.diagnostics[0].messageText, /dependency/)
  writeFileSync(join(dir, "src/Echo.idr"), dep.replaceAll("String", "Bits32"))
  const [next, broken] = exercise(dir, "utf-8", [open, use, close])
  assert.notEqual(next.configIdentity, config.configIdentity)
  assert.ok(broken.diagnostics[0].messageText)
})
