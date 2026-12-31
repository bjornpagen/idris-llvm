// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import { createHash } from "node:crypto"
import { closeSync, lstatSync, openSync, readFileSync, readSync, realpathSync } from "node:fs"
import { join, resolve } from "node:path"
import { isRecord, scalarTypes, Unsupported, type Contract, type Shape, type Span } from "./contract.js"

export type Encoding = "utf-8" | "utf-16"
type Name = { readonly name: string; readonly span?: Span }
type Segment = [number, number, number, number, 0 | 1]
const identifier = /^[$_\p{ID_Start}][$\p{ID_Continue}]*$/u
const reserved = new Set(("arguments await break case catch class const continue debugger default delete do else enum " +
  "eval export extends false finally for function if implements import in instanceof interface let new null " +
  "package private protected public return static super switch this throw true try typeof var void while with yield").split(" "))

export const sha256 = (bytes: Uint8Array) => createHash("sha256").update(bytes).digest("hex")

function nativeRelease(root: string) {
  const store = join(root, "build/self"), marker = join(store, "native.run")
  const name = lstatSync(marker, { throwIfNoEntry: false })?.isFile() ? readFileSync(marker, "utf8").trim() : ""
  if (!/^run\.[A-Za-z0-9]{8}$/.test(name) || !lstatSync(join(store, name), { throwIfNoEntry: false })?.isDirectory())
    throw new Error("No native compiler selected. Run ./dev self.")
  return join(store, name)
}

export function toolchain(root: string | undefined, source: string, packages: readonly string[] = []) {
  const base = resolve(root ?? process.env["IDRIS_LLVM_ROOT"] ?? resolve(import.meta.dirname, "../../.."))
  // The test driver stages one native release in a private directory.
  const staged = process.env["IDRIS_LLVM_HOSTED"]
  const dir = staged ? realpathSync(staged) : nativeRelease(base)
  const checker = join(dir, staged ? "exec/idris-llvm" : "stage3/idris-llvm")
  const prefix = join(dir, staged ? "prefix" : "stage3/prefix")
  const runtime = join(dir, staged ? "runtime" : "build/dev/runtime")
  const fd = openSync(checker, "r"), head = Buffer.alloc(2)
  try {
    if (readSync(fd, head) !== head.length || head.toString() === "#!")
      throw new Error("Expected a native idris-llvm executable. Run ./dev self.")
  } finally { closeSync(fd) }
  return {
    source, checker,
    args: ["--source-dir", source, "--prefix", prefix, ...packages.flatMap(p => ["-p", p])],
    env: { ...process.env, IDRIS_LLVM_ROOT: base, IDRIS_LLVM_RUNTIME_DIR: runtime }
  }
}

// The checker counts Unicode scalars; protocol encodings count from start of file.
export function positions(source: string, encoding: Encoding) {
  const size = encoding === "utf-8" ? Buffer.byteLength : (s: string) => s.length
  const lines = source.split("\n"), starts: number[] = []
  for (let i = 0, offset = 0; i < lines.length; i++) { starts.push(offset); offset += size(lines[i]!) + 1 }
  const point = (row: number, column: number) => {
    const start = starts[row], line = lines[row]
    return start === undefined || line === undefined ? size(source) : start + size([...line].slice(0, column).join(""))
  }
  return {
    size,
    range(span: Span | undefined) {
      if (!span) return { start: 0, length: 0 }
      const start = point(span.line, span.column)
      return { start, length: Math.max(0, point(span.endLine, span.endColumn) - start) }
    },
    exact(span: Span, text: string) {
      const line = lines[span.line]
      return line !== undefined && span.line === span.endLine && [...line].slice(span.column, span.endColumn).join("") === text
    }
  }
}

export function project(c: Contract, release: Uint8Array, pos: ReturnType<typeof positions>) {
  const mappings: Segment[] = []
  let text = "", offset = 0
  function put(word: string, span?: Span) {
    const size = pos.size(word)
    if (span) {
      const { start, length } = pos.range(span)
      if (length > 0) mappings.push([offset, size, start, length, pos.exact(span, word) ? 0 : 1])
    }
    text += word
    offset += size
  }
  const key = (item: Name) => {
    put("readonly ")
    put(identifier.test(item.name) ? item.name : JSON.stringify(item.name), item.span)
    put(": ")
  }

  const names = new Map<string, string>()
  const used = new Set(["Effect", "Scope", "ModuleLoadError", "Service", "ContractHash",
    "ReadonlyArray", "Uint8Array", "idris"])
  for (const d of c.types) {
    const leaf = d.name.split(".").at(-1)!
    let alias = /^[\p{Lu}][\p{ID_Continue}]*$/u.test(leaf) ? leaf : "IdrisType"
    while (used.has(alias)) alias += "_"
    names.set(d.name, alias)
    used.add(alias)
  }
  function type(s: Shape, at: Name): string {
    if (typeof s === "string") {
      const name = scalarTypes.get(s) ?? names.get(s)
      if (!name) throw new Unsupported(`${at.name} has no codec for ${s}. Use a closed data type.`, at)
      return name
    }
    if ("list" in s) return s.list === "Bits8" ? "Uint8Array" : `ReadonlyArray<${type(s.list, at)}>`
    return `{ readonly _tag: "Nothing" } | { readonly _tag: "Just"; readonly value: ${type(s.maybe, at)} }`
  }

  put(`import type { Effect, Scope } from "effect"\nexport type ContractHash = "${sha256(release)}"\nimport type { ModuleLoadError } from "@idris-llvm/idris2ts"\nexport type { ModuleLoadError }\n`)
  for (const d of c.types) {
    put("export type "); put(names.get(d.name)!, d.span); put(" = ")
    for (const [i, ctor] of d.constructors.entries()) {
      put(i === 0 ? "{ " : " | { ")
      if (!isRecord(d)) { put("readonly _tag: "); put(JSON.stringify(ctor.name), ctor.span); put("; ") }
      for (const item of ctor.fields) { key(item); put(type(item.type, item) + "; ") }
      put("}")
    }
    put("\n")
  }
  put("export interface Service {\n")
  for (const op of c.operations) {
    key(op); put("(")
    for (const [index, arg] of op.args.entries()) {
      if (index > 0) put(", ")
      put(identifier.test(arg.name) && !reserved.has(arg.name) ? arg.name : "$arg" + index, arg.span)
      put(": " + type(arg.type, arg))
    }
    put(`) => Effect.Effect<${type(op.result, op)}, ${op.failure === undefined ? "never" : type(op.failure, op)}, never>\n`)
  }
  put("}\ndeclare const idris: { readonly open: Effect.Effect<Service, ModuleLoadError, Scope.Scope> }\nexport default idris\n")
  return { extension: ".ts", text, mappings }
}

// Framing counts bytes even when the mapper negotiates UTF-16 positions.
export async function* messages(stream: AsyncIterable<Buffer>) {
  let buf: Buffer = Buffer.alloc(0)
  for await (const chunk of stream) {
    buf = Buffer.concat([buf, chunk])
    for (;;) {
      const end = buf.indexOf("\r\n\r\n")
      if (end < 0) break
      const size = Number(/^Content-Length:\s*(\d+)\s*$/im.exec(buf.toString("ascii", 0, end))?.[1])
      if (!Number.isSafeInteger(size)) throw new Error("Missing JSON-RPC message length")
      const next = end + 4 + size
      if (buf.length < next) break
      yield JSON.parse(buf.toString("utf8", end + 4, next)) as { id?: number | string }
      buf = buf.subarray(next)
    }
  }
  if (buf.length) throw new Error("Incomplete JSON-RPC frame")
}

export function frame(payload: unknown) {
  const body = JSON.stringify(payload)
  return `Content-Length: ${Buffer.byteLength(body)}\r\n\r\n${body}`
}
