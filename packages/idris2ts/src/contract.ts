// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
export type Shape = string | { readonly list: Shape } | { readonly maybe: Shape }
export type Span = { line: number; column: number; endLine: number; endColumn: number }
type Located = { readonly span?: Span }
type Named = Located & { readonly name: string }
export type Field = Named & { readonly type: Shape }
type Constructor = Named & { readonly fields: readonly Field[] }
export type Definition = Named & { readonly constructors: readonly [Constructor, ...Constructor[]] }
export type Operation = Named & {
  readonly id: number
  readonly args: readonly Field[]
  readonly result: Shape
  readonly failure?: Shape
}
export type Contract = {
  readonly module: string
  readonly types: readonly Definition[]
  readonly operations: readonly Operation[]
  readonly dependencies: readonly string[]
}

export class Unsupported extends Error {
  readonly span: Span | undefined
  constructor(reason: string, at: Located) {
    super(reason)
    this.span = at.span
  }
}

export const isRecord = (d: Definition) =>
  d.constructors.length === 1 && d.constructors[0].fields.length !== 0

function distinct<T extends Named>(xs: readonly T[], key: (x: T) => string | number = x => x.name) {
  const keys = new Set<string | number>()
  for (const item of xs) {
    if (!item.name || keys.has(key(item))) throw new Unsupported(`Invalid or duplicate name or ID for ${item.name}`, item)
    keys.add(key(item))
  }
  return xs
}

// Tags 13–15 carry child shapes or a qualified name. Bytes has its own tag
// even though it shares a JS representation with List Bits8.
export const scalars: readonly (string | undefined)[] = [
  "Unit", "Bool", "Int", "Int8", "Int16", "Int32", "Int64", "Bits8", "Bits16", "Bits32",
  "Bits64", "Double", "String", undefined, undefined, undefined, "Bytes"
]
const utf8 = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true })

function reader(bytes: Uint8Array, format: string) {
  let i = 0
  function invalid(reason: string): never { throw new Error(`${format} at byte ${i}: ${reason}`) }
  function byte() { return bytes[i++] ?? invalid("truncated input") }
  function flag() {
    const n = byte()
    return n === 0 || n === 1 ? n : invalid("invalid presence tag")
  }
  function u32() {
    let n = 0
    for (let shift = 0; ; shift += 7) {
      const part = byte()
      if (shift === 28 && part > 15) invalid("u32 overflow")
      if (shift > 0 && part === 0) invalid("overlong u32")
      n += (part & 127) * 2 ** shift
      if (part < 128) return n
    }
  }
  function text() {
    const n = u32()
    if (n > bytes.length - i) invalid("truncated text")
    const s = utf8.decode(bytes.subarray(i, i + n))
    i += n
    return s
  }
  function list<T>(item: () => T): T[] {
    const items = []
    for (let count = u32(); count > 0; --count) items.push(item())
    return items
  }
  return { invalid, byte, flag, u32, text, list, pos: () => i }
}

// Keep canonical bytes for the digest. Cutting editor-only spans at their
// actual parse boundaries avoids a second, potentially divergent serializer.
function decode(bytes: Uint8Array, expected: 0 | 1) {
  const { byte, flag, u32, text, list, invalid, pos } = reader(bytes, "IDRC")
  function location(): Located {
    if (flag() === 0) return {}
    const span = { line: u32(), column: u32(), endLine: u32(), endColumn: u32() }
    if (span.endLine < span.line || (span.line === span.endLine && span.endColumn < span.column))
      invalid("reversed source span")
    return { span }
  }
  if (byte() !== 73 || byte() !== 68 || byte() !== 82 || byte() !== 67) invalid("bad magic")
  if (byte() !== 1) invalid("unsupported version")
  const kind = byte()
  if (expected === 1 && kind === 2) {
    const error = new Unsupported(text(), location())
    if (pos() !== bytes.length) invalid("trailing diagnostic data")
    throw error
  }
  if (kind !== expected) invalid("unexpected product kind")
  const release = new Uint8Array(bytes.length)
  let from = 0, used = 0
  function keep() {
    release.set(bytes.subarray(from, pos()), used)
    used += pos() - from
  }
  function named(): Named {
    const name = text()
    if (kind === 0) return { name }
    keep()
    const at = location()
    from = pos()
    return { name, ...at }
  }
  function shape(): Shape {
    const tag = byte()
    if (tag === 13) return { list: shape() }
    if (tag === 14) return { maybe: shape() }
    if (tag === 15) {
      const ref = text()
      if (!ref.includes(".")) invalid("unqualified type reference")
      return ref
    }
    return scalars[tag] ?? invalid("unsupported shape")
  }
  const fields = () => distinct(list(() => ({ ...named(), type: shape() })))
  function operation(): Operation {
    const op = { ...named(), id: u32(), args: fields(), result: shape() }
    return flag() ? { ...op, failure: shape() } : op
  }
  function definition(): Definition {
    const d = named()
    const [first, ...more] = distinct(list(() => ({ ...named(), fields: fields() })))
    if (!first) return invalid("empty public data type")
    const def: Definition = { ...d, constructors: [first, ...more] }
    for (const ctor of def.constructors) {
      if (!isRecord(def) && ctor.fields.some(f => f.name === "_tag"))
        throw new Unsupported(`${d.name}.${ctor.name} reserves _tag for its constructor`, ctor)
    }
    return def
  }
  const module = text()
  const operations = distinct(list(operation))
  if (!module || !operations.length) invalid("empty interface")
  distinct(operations, op => op.id)
  const types = distinct(list(definition))
  keep()
  release[5] = 0
  const dependencies = kind === 1 ? list(text) : []
  if (pos() !== bytes.length) invalid("trailing contract data")
  return { contract: { module, operations, types, dependencies }, release: release.subarray(0, used) }
}

export function editor(bytes: Uint8Array) { return decode(bytes, 1) }

function oneSection(module: WebAssembly.Module, name: string) {
  const [data, extra] = WebAssembly.Module.customSections(module, name)
  if (!data || extra) throw new Error("Expected one " + name + " section")
  return data
}

export function section(module: WebAssembly.Module) {
  if (WebAssembly.Module.imports(module).length !== 0) throw new TypeError("Unexpected Wasm imports")
  const bytes = new Uint8Array(oneSection(module, "target_features"))
  const { byte, list, text, pos, invalid } = reader(bytes, "target_features")
  const features = new Map(list(() => {
    const flag = byte()
    if (flag !== 43 && flag !== 45) invalid("invalid feature flag")
    return [text(), flag === 43] as const
  }))
  if (pos() !== bytes.length) invalid("trailing data")
  if (!features.get("memory64") || !features.get("simd128")) invalid("expected +memory64 and +simd128")
  return oneSection(module, "idris2ts")
}

export function parseSection(bytes: ArrayBuffer) {
  return decode(new Uint8Array(bytes), 0).contract
}
