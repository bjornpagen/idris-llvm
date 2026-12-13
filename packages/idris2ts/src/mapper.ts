// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import { spawn } from "node:child_process"
import { createHash } from "node:crypto"
import { existsSync, globSync, readFileSync } from "node:fs"
import { dirname, resolve } from "node:path"
import * as S from "effect/Schema"
import { editor, Unsupported } from "./contract.js"
import { positions, project, type Encoding } from "./project.js"
import { defaultRoot, toolchain } from "./compiler.js"
import { frame, messages } from "./protocol.js"

const opts = S.decodeUnknownSync(S.Struct({
  sourceDir: S.optionalKey(S.String),
  compilerRoot: S.optionalKey(S.String),
  packages: S.optionalKey(S.Array(S.NonEmptyString))
}), { onExcessProperty: "error" })

function open(config: string, options: unknown) {
  const configDir = config ? dirname(config) : process.cwd()
  const o = opts(options ?? {})
  const source = resolve(configDir, o.sourceDir ?? ".")
  const root = resolve(configDir, o.compilerRoot ?? defaultRoot())
  const tools = toolchain(root, source, o.packages ?? [])
  // TypeScript opens a project before sending the first root. Watch source
  // dependencies up front so a saved edit invalidates unchanged importers.
  const files = globSync("**/*.idr", { cwd: source, exclude: ["**/node_modules/**", "**/build/**", "**/dist/**"] })
  const watchedFiles = [tools.checker, ...files.sort().map(file => resolve(source, file))]
  const hash = createHash("sha256").update(JSON.stringify([tools.args, watchedFiles]))
  for (const file of watchedFiles) if (existsSync(file)) hash.update(createHash("sha256").update(readFileSync(file)).digest())
  const configIdentity = hash.digest("hex")
  return { ...tools, configIdentity, watchedFiles, edits: new Map<string, string>() }
}
type Project = ReturnType<typeof open>

async function check(p: Project, file: string, source: string) {
  const proc = spawn(p.checker, ["--interface", ...p.args, file], { cwd: p.source, env: p.env })
  const chunks: Buffer[] = []
  let stderr = ""
  proc.stdout.on("data", chunk => chunks.push(chunk))
  proc.stderr.setEncoding("utf8").on("data", chunk => stderr += chunk)
  const status = await new Promise<number | null>((done, fail) => {
    proc.once("error", fail)
    proc.once("close", done)
    proc.stdin.on("error", fail)
    proc.stdin.end(source)
  })
  if (!chunks.length) throw new Error(stderr.trim() || `Idris checker exited with status ${status}`)
  const checked = editor(Buffer.concat(chunks))
  if (status !== 0) throw new Error(stderr.trim() || `Idris checker exited with status ${status}`)
  return checked
}

async function transform(p: Project, file: string, content: string, encoding: Encoding) {
  const pos = positions(content, encoding)
  try {
    const path = resolve(file)
    if (existsSync(path) && readFileSync(path, "utf8") === content) p.edits.delete(path)
    else p.edits.set(path, content)
    const { contract, release } = await check(p, path, content)
    for (const dep of contract.dependencies) {
      const fileName = resolve(p.source, dep)
      const edit = p.edits.get(fileName)
      if (fileName === path || edit === undefined) continue
      if (!existsSync(fileName) || readFileSync(fileName, "utf8") !== edit)
        throw new Error(`Save the edited Idris dependency ${dep} before checking this import.`)
      p.edits.delete(fileName)
    }
    return project(contract, release, pos)
  } catch (e) {
    const messageText = e instanceof Error ? e.message : String(e)
    const span = e instanceof Unsupported ? e.span : undefined
    const diagnostic = { code: 1, messageText, ...pos.range(span) }
    return { extension: ".ts", text: "export {}\n", diagnostics: [diagnostic] }
  }
}

const handle = { projectHandle: S.String }
const request = S.decodeUnknownSync(S.Union([
  S.Struct({ method: S.Literal("initialize"), params: S.Struct({ positionEncodings: S.Array(S.String) }) }),
  S.Struct({ method: S.Literal("openProject"), params: S.Struct({
    ...handle, configFileName: S.String, options: S.optionalKey(S.Unknown)
  }) }),
  S.Struct({ method: S.Literal("transform"), params: S.Struct({ ...handle, fileName: S.String, content: S.String }) }),
  S.Struct({ method: S.Literal("closeProject"), params: S.Struct(handle) })
]))

const projects = new Map<string, Project>()
let encoding: Encoding
function dispatch(message: unknown) {
  const r = request(message)
  switch (r.method) {
    case "initialize": {
      const chosen = r.params.positionEncodings.find(e => e === "utf-8" || e === "utf-16")
      if (!chosen) throw new Error("Idris requires UTF-8 or UTF-16 positions")
      encoding = chosen
      return { positionEncoding: chosen, diagnosticSource: "idris" }
    }
    case "openProject": {
      const { configFileName, projectHandle, options } = r.params
      const p = open(configFileName, options)
      projects.set(projectHandle, p)
      return { configIdentity: p.configIdentity, watchedFiles: p.watchedFiles }
    }
    case "closeProject":
      projects.delete(r.params.projectHandle)
      return null
    case "transform": {
      const p = projects.get(r.params.projectHandle)
      if (!p) throw new Error("Idris project is closed")
      return transform(p, r.params.fileName, r.params.content, encoding)
    }
  }
}

for await (const message of messages(process.stdin)) {
  const id = message.id
  const send = (reply: unknown) => {
    if (id === undefined) return
    process.stdout.write(frame(reply))
  }
  try {
    const result = await dispatch(message)
    send({ jsonrpc: "2.0", id, result })
  } catch (e) {
    send({ jsonrpc: "2.0", id, error: { code: -32602, message: String(e) } })
  }
}
