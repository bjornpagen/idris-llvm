// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import { createHash } from "node:crypto"
import { isRecord, Unsupported, type Contract, type Field, type Shape, type Span } from "./contract.js"
import { primitive } from "./wire.js"

export type Encoding = "utf-8" | "utf-16"
type Name = { readonly name: string; readonly span?: Span }
type Segment = [number, number, number, number, 0 | 1]
const identifier = /^[$_\p{ID_Start}][$\p{ID_Continue}]*$/u
const reserved = new Set(("arguments await break case catch class const continue debugger default delete do else enum " +
  "eval export extends false finally for function if implements import in instanceof interface let new null " +
  "package private protected public return static super switch this throw true try typeof var void while with yield").split(" "))

// The checker counts Unicode scalars. Source files use line-relative coordinates,
// whereas both protocol encodings count from the beginning of the file.
export function positions(source: string, encoding: Encoding) {
  const size = encoding === "utf-8" ? Buffer.byteLength : (s: string) => s.length
  const lines = source.split("\n")
  const starts: number[] = []
  let offset = 0
  for (const line of lines) {
    starts.push(offset)
    offset += size(line) + 1
  }
  function point(row: number, column: number) {
    const start = starts[row]
    const line = lines[row]
    if (start === undefined || line === undefined) return size(source)
    return start + size([...line].slice(0, column).join(""))
  }
  function range(span: Span | undefined) {
    if (!span) return { start: 0, length: 0 }
    const start = point(span.line, span.column)
    return { start, length: Math.max(0, point(span.endLine, span.endColumn) - start) }
  }
  function exact(span: Span, text: string) {
    const line = lines[span.line]
    return line !== undefined && span.line === span.endLine &&
      [...line].slice(span.column, span.endColumn).join("") === text
  }
  return { range, exact, size }
}

export function project(c: Contract, release: Uint8Array, pos: ReturnType<typeof positions>) {
  const mappings: Segment[] = []
  let text = ""
  let offset = 0
  function put(word: string, span?: Span) {
    const size = pos.size(word)
    if (span) {
      const { start, length } = pos.range(span)
      if (length > 0) mappings.push([offset, size, start, length, pos.exact(span, word) ? 0 : 1])
    }
    text += word
    offset += size
  }
  function key(item: Name) {
    put("readonly ")
    put(identifier.test(item.name) ? item.name : JSON.stringify(item.name), item.span)
    put(": ")
  }

  // Type positions require identifiers. Keep qualified names distinct even if
  // two imported modules both define a type named Error.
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
      const name = primitive.get(s)?.ts ?? names.get(s)
      if (!name) throw new Unsupported(`${at.name} has no codec for ${s}. Use a closed data type.`, at)
      return name
    }
    if ("list" in s) return s.list === "Bits8" ? "Uint8Array" : `ReadonlyArray<${type(s.list, at)}>`
    return `{ readonly _tag: "Nothing" } | { readonly _tag: "Just"; readonly value: ${type(s.maybe, at)} }`
  }
  function fields(items: readonly Field[]) {
    for (const item of items) {
      key(item)
      put(type(item.type, item) + "; ")
    }
  }

  put('import type { Effect, Scope } from "effect"\n')
  put(`export type ContractHash = "${createHash("sha256").update(release).digest("hex")}"\n`)
  put('import type { ModuleLoadError } from "@idris-llvm/idris2ts"\nexport type { ModuleLoadError }\n')
  for (const d of c.types) {
    put("export type ")
    put(names.get(d.name)!, d.span)
    put(" = ")
    for (const [i, ctor] of d.constructors.entries()) {
      put(i === 0 ? "{ " : " | { ")
      if (!isRecord(d)) {
        put("readonly _tag: ")
        put(JSON.stringify(ctor.name), ctor.span)
        put("; ")
      }
      fields(ctor.fields)
      put("}")
    }
    put("\n")
  }
  put("export interface Service {\n")
  for (const op of c.operations) {
    key(op)
    put("(")
    for (const [index, arg] of op.args.entries()) {
      if (index > 0) put(", ")
      const ordinary = identifier.test(arg.name) && !reserved.has(arg.name)
      put(ordinary ? arg.name : "$arg" + index, arg.span)
      put(": " + type(arg.type, arg))
    }
    const failure = op.failure === undefined ? "never" : type(op.failure, op)
    put(`) => Effect.Effect<${type(op.result, op)}, ${failure}, never>\n`)
  }
  put("}\ndeclare const idris: { readonly open: Effect.Effect<Service, ModuleLoadError, Scope.Scope> }\nexport default idris\n")
  return { extension: ".ts", text, mappings }
}
