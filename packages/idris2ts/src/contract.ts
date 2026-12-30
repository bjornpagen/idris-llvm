// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
export type Shape = string | { readonly list: Shape } | { readonly maybe: Shape }
export type Span = { line: number; column: number; endLine: number; endColumn: number }
type Located = { readonly span?: Span }
type Named = Located & { readonly name: string }
type Field = Named & { readonly type: Shape }
type Constructor = Named & { readonly fields: readonly Field[] }
type Definition = Named & { readonly constructors: readonly [Constructor, ...Constructor[]] }
type Operation = Named & {
  readonly id: number; readonly args: readonly Field[]; readonly result: Shape; readonly failure?: Shape
}
export type Contract = {
  readonly module: string; readonly types: readonly Definition[]
  readonly operations: readonly Operation[]; readonly dependencies: readonly string[]
}

export class Unsupported extends Error {
  readonly span: Span | undefined
  constructor(reason: string, at: Located) { super(reason); this.span = at.span }
}

export const isRecord = (d: Definition) => d.constructors.length === 1 && d.constructors[0].fields.length !== 0

const utf8 = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true })
const encoder = new TextEncoder()

function distinct<T extends Named>(xs: readonly T[], key: (x: T) => string | number = x => x.name) {
  const keys = new Set<string | number>()
  for (const item of xs) {
    const k = key(item)
    if (!item.name || keys.has(k)) throw new Unsupported(`Invalid or duplicate name or ID for ${item.name}`, item)
    keys.add(k)
  }
  return xs
}

// A call owns its input until the bulk copy. No DataView survives a Wasm call.
class Writer {
  view = new DataView(new ArrayBuffer(64))
  pos = 0
  take(size: number) {
    const start = this.pos
    this.pos += size
    if (!Number.isSafeInteger(this.pos)) throw new RangeError("Input exceeds JS addressable memory")
    if (this.pos > this.view.byteLength)
      this.view = new DataView(this.view.buffer.transfer(Math.max(this.pos, this.view.byteLength * 2)))
    return start
  }
}

class Reader {
  pos = 0
  constructor(readonly view: DataView) {}
  take(size: number) {
    const start = this.pos
    this.pos += size
    if (this.pos > this.view.byteLength) throw new RangeError("Truncated result")
    return start
  }
}

interface Codec { write: (w: Writer, x: unknown) => void; read: (r: Reader) => unknown }

function expect(ok: boolean, type: string): asserts ok {
  if (!ok) throw new TypeError("Expected " + type)
}

type IntKind = "Int8" | "Uint8" | "Int16" | "Uint16" | "Int32" | "Uint32" | "BigInt64" | "BigUint64"
function int(size: 1 | 2 | 4 | 8, signed: boolean, kind: IntKind): Codec {
  const limit = 1n << BigInt(size * 8 - (signed ? 1 : 0))
  const low = signed ? -limit : 0n, high = limit - 1n
  const put: (this: DataView, i: number, x: never, le?: boolean) => void = DataView.prototype[`set${kind}`]
  const get: (this: DataView, i: number, le?: boolean) => number | bigint = DataView.prototype[`get${kind}`]
  return {
    write(w, x) {
      const ok = size === 8
        ? typeof x === "bigint" && x >= low && x <= high
        : typeof x === "number" && Number.isInteger(x) && x >= Number(low) && x <= Number(high)
      if (!ok) throw new RangeError(`Expected integer in [${low}, ${high}]`)
      const i = w.take(size)
      put.call(w.view, i, x as never, true)
    },
    read: r => get.call(r.view, r.take(size), true)
  }
}

const u8 = int(1, false, "Uint8"), u32 = int(4, false, "Uint32"), i64 = int(8, true, "BigInt64")

const bytes: Codec = {
  write(w, x) {
    expect(x instanceof Uint8Array, "Uint8Array")
    u32.write(w, x.length)
    const start = w.take(x.length)
    new Uint8Array(w.view.buffer, start, x.length).set(x)
  },
  read(r) {
    const size = u32.read(r) as number, start = r.take(size)
    return new Uint8Array(r.view.buffer, r.view.byteOffset + start, size).slice()
  }
}

// IDRC tag -> [Idris name, TS type, wire codec]. Tags 13-15 carry List, Maybe, or Named.
const scalarTable: readonly (readonly [string, string, Codec] | undefined)[] = [
  ["Unit", "void", { write: (_, x) => expect(x === undefined, "undefined"), read: () => undefined }],
  ["Bool", "boolean", {
    write(w, x) { expect(typeof x === "boolean", "boolean"); u8.write(w, Number(x)) },
    read(r) { const tag = u8.read(r) as number; expect(tag <= 1, "boolean tag"); return tag === 1 }
  }],
  ["Int", "bigint", i64],
  ["Int8", "number", int(1, true, "Int8")],
  ["Int16", "number", int(2, true, "Int16")],
  ["Int32", "number", int(4, true, "Int32")],
  ["Int64", "bigint", i64],
  ["Bits8", "number", u8],
  ["Bits16", "number", int(2, false, "Uint16")],
  ["Bits32", "number", u32],
  ["Bits64", "bigint", int(8, false, "BigUint64")],
  ["Double", "number", {
    write(w, x) { expect(typeof x === "number", "double"); const i = w.take(8); w.view.setFloat64(i, x, true) },
    read: r => r.view.getFloat64(r.take(8), true)
  }],
  ["String", "string", {
    write(w, x) {
      if (typeof x !== "string" || !x.isWellFormed()) throw new TypeError("Expected Unicode string")
      bytes.write(w, encoder.encode(x))
    },
    read: r => utf8.decode(bytes.read(r) as Uint8Array)
  }],
  undefined, undefined, undefined,
  ["Bytes", "Uint8Array", bytes]
]

export const scalarTypes: ReadonlyMap<string, string> = new Map(scalarTable.flatMap(x => x ? [[x[0], x[1]] as const] : []))
const primitiveCodecs = new Map(scalarTable.flatMap(x => x ? [[x[0], x[2]] as const] : []))

function field(x: unknown, name: string) {
  if (x === null || typeof x !== "object" || !Object.hasOwn(x, name)) throw new TypeError("Missing field " + name)
  return (x as Record<string, unknown>)[name]
}

type Variant = { readonly name: string; readonly slots: readonly { readonly name: string; readonly codec: Codec }[] }
// Mirrors runtime/rust/wasm/codec.rs tag widths: Record = 0 bytes, Maybe = 1 byte, tagged ADT = 4 bytes.
function variant(name: string, tag: Codec | undefined, variants: readonly Variant[]): Codec {
  return {
    write(w, x) {
      const n = tag ? variants.findIndex(v => v.name === field(x, "_tag")) : 0
      const v = variants[n]
      if (!v) throw new TypeError(`Unknown constructor for ${name}`)
      if (tag) tag.write(w, n)
      for (const s of v.slots) s.codec.write(w, field(x, s.name))
    },
    read(r) {
      const v = variants[tag ? (tag.read(r) as number) : 0]
      if (!v) throw new TypeError(`Unknown constructor for ${name}`)
      const out = Object.fromEntries(v.slots.map(s => [s.name, s.codec.read(r)]))
      if (tag) out["_tag"] = v.name
      return out
    }
  }
}

export function codecs(c: Contract) {
  const named = new Map<string, Codec>(primitiveCodecs)
  function shape(s: Shape): Codec {
    if (typeof s === "string") {
      const codec = named.get(s)
      if (!codec) throw new TypeError("Unknown wire type " + s)
      return codec
    }
    if ("list" in s) {
      if (s.list === "Bits8") return bytes
      const item = shape(s.list)
      return {
        write(w, xs) { expect(Array.isArray(xs), "list"); u32.write(w, xs.length); for (const x of xs) item.write(w, x) },
        read(r) { const xs = []; for (let n = u32.read(r) as number; n > 0; --n) xs.push(item.read(r)); return xs }
      }
    }
    return variant("Maybe", u8, [
      { name: "Nothing", slots: [] },
      { name: "Just", slots: [{ name: "value", codec: shape(s.maybe) }] }
    ])
  }

  for (const d of c.types) {
    if (named.has(d.name)) throw new TypeError("Reserved wire type " + d.name)
    named.set(d.name, { write: (w, x) => named.get(d.name)!.write(w, x), read: r => named.get(d.name)!.read(r) })
  }
  for (const d of c.types) {
    named.set(d.name, variant(d.name, isRecord(d) ? undefined : u32, d.constructors.map(ctor => ({
      name: ctor.name, slots: ctor.fields.map(f => ({ name: f.name, codec: shape(f.type) }))
    }))))
  }
  return c.operations.map(op => {
    const args = op.args.map(a => shape(a.type)), result = shape(op.result)
    const refusal = op.failure === undefined ? undefined : shape(op.failure)
    return {
      id: op.id, name: op.name,
      encode(xs: readonly unknown[]) {
        expect(xs.length === args.length, `${args.length} arguments for ${op.name}`)
        const w = new Writer()
        for (const [i, codec] of args.entries()) codec.write(w, xs[i])
        return new Uint8Array(w.view.buffer, 0, w.pos)
      },
      decode(status: number, view: DataView) {
        const codec = status === 0 ? result : status === 1 ? refusal : undefined
        if (!codec) throw new Error(`${op.name}: unexpected status ${status}`)
        const r = new Reader(view), value = codec.read(r)
        expect(r.pos === view.byteLength, "end of result")
        return { refused: status === 1, value }
      }
    }
  })
}

function reader(data: Uint8Array, format: string) {
  let i = 0
  const invalid = (reason: string): never => { throw new Error(`${format} at byte ${i}: ${reason}`) }
  const byte = () => data[i++] ?? invalid("truncated input")
  const flag = () => { const n = byte(); return n === 0 || n === 1 ? n : invalid("invalid presence tag") }
  function u32le() {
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
    const n = u32le()
    if (n > data.length - i) invalid("truncated text")
    const s = utf8.decode(data.subarray(i, i + n))
    i += n
    return s
  }
  function list<T>(item: () => T): T[] {
    const items = []
    for (let count = u32le(); count > 0; --count) items.push(item())
    return items
  }
  return { invalid, byte, flag, u32: u32le, text, list, pos: () => i }
}

// Keep canonical bytes for the digest by slicing out editor-only spans.
function decode(data: Uint8Array, expected: 0 | 1) {
  const { byte, flag, u32: readU32, text, list, invalid, pos } = reader(data, "IDRC")
  function location(): Located {
    if (flag() === 0) return {}
    const span = { line: readU32(), column: readU32(), endLine: readU32(), endColumn: readU32() }
    if (span.endLine < span.line || (span.line === span.endLine && span.endColumn < span.column))
      invalid("reversed source span")
    return { span }
  }
  if (byte() !== 73 || byte() !== 68 || byte() !== 82 || byte() !== 67) invalid("bad magic")
  if (byte() !== 1) invalid("unsupported version")
  const kind = byte()
  if (expected === 1 && kind === 2) {
    const error = new Unsupported(text(), location())
    if (pos() !== data.length) invalid("trailing diagnostic data")
    throw error
  }
  if (kind !== expected) invalid("unexpected product kind")
  const release = kind === 1 ? new Uint8Array(data.length) : undefined
  let from = 0, used = 0
  const keep = () => {
    if (!release) return
    release.set(data.subarray(from, pos()), used)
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
      return ref.includes(".") ? ref : invalid("unqualified type reference")
    }
    return scalarTable[tag]?.[0] ?? invalid("unsupported shape")
  }
  const fields = () => distinct(list(() => ({ ...named(), type: shape() })))
  function operation(): Operation {
    const op = { ...named(), id: readU32(), args: fields(), result: shape() }
    return flag() ? { ...op, failure: shape() } : op
  }
  function definition(): Definition {
    const d = named()
    const [first, ...more] = distinct(list(() => ({ ...named(), fields: fields() })))
    if (!first) return invalid("empty public data type")
    const def: Definition = { ...d, constructors: [first, ...more] }
    if (!isRecord(def))
      for (const ctor of def.constructors)
        if (ctor.fields.some(f => f.name === "_tag"))
          throw new Unsupported(`${d.name}.${ctor.name} reserves _tag for its constructor`, ctor)
    return def
  }
  const module = text(), operations = distinct(list(operation))
  if (!module || !operations.length) invalid("empty interface")
  distinct(operations, op => op.id)
  const types = distinct(list(definition))
  if (release) { keep(); release[5] = 0 }
  const dependencies = kind === 1 ? list(text) : []
  if (pos() !== data.length) invalid("trailing contract data")
  return { contract: { module, operations, types, dependencies }, release: release ? release.subarray(0, used) : data }
}

export const editor = (data: Uint8Array) => decode(data, 1)

function oneSection(module: WebAssembly.Module, name: string) {
  const [data, extra] = WebAssembly.Module.customSections(module, name)
  if (!data || extra) throw new Error("Expected one " + name + " section")
  return data
}

export function section(module: WebAssembly.Module) {
  if (WebAssembly.Module.imports(module).length !== 0) throw new TypeError("Unexpected Wasm imports")
  const data = new Uint8Array(oneSection(module, "target_features"))
  const { byte, list, text, pos, invalid } = reader(data, "target_features")
  const features = new Map(list(() => {
    const f = byte()
    if (f !== 43 && f !== 45) invalid("invalid feature flag")
    return [text(), f === 43] as const
  }))
  if (pos() !== data.length) invalid("trailing data")
  if (!features.get("memory64") || !features.get("simd128")) invalid("expected +memory64 and +simd128")
  return oneSection(module, "idris2ts")
}

export const parseSection = (data: ArrayBuffer) => decode(new Uint8Array(data), 0).contract
