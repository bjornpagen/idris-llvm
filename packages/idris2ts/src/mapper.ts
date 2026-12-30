// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import { spawn } from "node:child_process"
import { createHash } from "node:crypto"
import { existsSync, globSync, readFileSync } from "node:fs"
import { dirname, resolve } from "node:path"
import { editor, Unsupported } from "./contract.js"
import { positions, project, toolchain, type Encoding } from "./project.js"
import { frame, messages } from "./protocol.js"

const isObj = (x: unknown): x is Record<string, unknown> => x !== null && typeof x === "object" && !Array.isArray(x)
const str = (x: unknown, label: string) => {
  if (typeof x !== "string") throw new TypeError("Expected string for " + label)
  return x
}

function parseOpts(raw: unknown) {
  const x = raw ?? {}
  if (!isObj(x)) throw new TypeError("Expected options object")
  for (const k of Object.keys(x))
    if (k !== "sourceDir" && k !== "compilerRoot" && k !== "packages") throw new TypeError("Unknown option " + k)
  const out: { sourceDir?: string; compilerRoot?: string; packages?: string[] } = {}
  if ("sourceDir" in x) out.sourceDir = str(x["sourceDir"], "sourceDir")
  if ("compilerRoot" in x) out.compilerRoot = str(x["compilerRoot"], "compilerRoot")
  if ("packages" in x) {
    const ps = x["packages"]
    if (!Array.isArray(ps) || ps.some(p => typeof p !== "string" || !p)) throw new TypeError("Invalid packages")
    out.packages = ps
  }
  return out
}

function open(config: string, options: unknown) {
  const configDir = config ? dirname(config) : process.cwd(), o = parseOpts(options)
  const source = resolve(configDir, o.sourceDir ?? ".")
  const tools = toolchain(o.compilerRoot !== undefined ? resolve(configDir, o.compilerRoot) : undefined, source, o.packages)
  const files = globSync("**/*.idr", { cwd: source, exclude: ["**/node_modules/**", "**/build/**", "**/dist/**"] })
  const watchedFiles = [tools.checker, ...files.sort().map(file => resolve(source, file))]
  const hash = createHash("sha256").update(JSON.stringify([tools.args, watchedFiles]))
  for (const file of watchedFiles) if (existsSync(file)) hash.update(createHash("sha256").update(readFileSync(file)).digest())
  return { ...tools, configIdentity: hash.digest("hex"), watchedFiles, edits: new Map<string, string>() }
}
type Project = ReturnType<typeof open>

async function check(p: Project, file: string, source: string) {
  const proc = spawn(p.checker, ["--interface", ...p.args, file], { cwd: p.source, env: p.env })
  const chunks: Buffer[] = []
  let stderr = ""
  proc.stdout.on("data", chunk => chunks.push(chunk))
  proc.stderr.setEncoding("utf8").on("data", chunk => stderr += chunk)
  const status = await new Promise<number | null>((done, fail) => {
    proc.once("error", fail); proc.once("close", done); proc.stdin.on("error", fail); proc.stdin.end(source)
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
      const fileName = resolve(p.source, dep), edit = p.edits.get(fileName)
      if (fileName === path || edit === undefined) continue
      if (!existsSync(fileName) || readFileSync(fileName, "utf8") !== edit)
        throw new Error(`Save the edited Idris dependency ${dep} before checking this import.`)
      p.edits.delete(fileName)
    }
    return project(contract, release, pos)
  } catch (e) {
    const messageText = e instanceof Error ? e.message : String(e)
    const span = e instanceof Unsupported ? e.span : undefined
    return { extension: ".ts", text: "export {}\n", diagnostics: [{ code: 1, messageText, ...pos.range(span) }] }
  }
}

const projects = new Map<string, Project>()
let encoding: Encoding = "utf-8"
function dispatch(message: unknown) {
  if (!isObj(message) || !isObj(message["params"])) throw new TypeError("Invalid JSON-RPC request")
  const p = message["params"]
  switch (message["method"]) {
    case "initialize": {
      const encs = p["positionEncodings"]
      if (!Array.isArray(encs) || encs.some(e => typeof e !== "string")) throw new TypeError("Invalid positionEncodings")
      const chosen = encs.find((e): e is Encoding => e === "utf-8" || e === "utf-16")
      if (!chosen) throw new Error("Idris requires UTF-8 or UTF-16 positions")
      encoding = chosen
      return { positionEncoding: chosen, diagnosticSource: "idris" }
    }
    case "openProject": {
      const proj = open(str(p["configFileName"], "configFileName"), p["options"])
      projects.set(str(p["projectHandle"], "projectHandle"), proj)
      return { configIdentity: proj.configIdentity, watchedFiles: proj.watchedFiles }
    }
    case "closeProject":
      projects.delete(str(p["projectHandle"], "projectHandle"))
      return null
    case "transform": {
      const proj = projects.get(str(p["projectHandle"], "projectHandle"))
      if (!proj) throw new Error("Idris project is closed")
      return transform(proj, str(p["fileName"], "fileName"), str(p["content"], "content"), encoding)
    }
    default:
      throw new Error(`Unknown method ${String(message["method"])}`)
  }
}

for await (const message of messages(process.stdin)) {
  const id = message.id
  const send = (reply: unknown) => { if (id !== undefined) process.stdout.write(frame(reply)) }
  try { send({ jsonrpc: "2.0", id, result: await dispatch(message) }) }
  catch (e) { send({ jsonrpc: "2.0", id, error: { code: -32602, message: String(e) } }) }
}
