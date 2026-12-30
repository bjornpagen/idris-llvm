// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import { isRecord, utf8, type Contract, type Definition, type Field, type Shape } from "./contract.js"

// A call owns its input until the bulk copy. No DataView survives a Wasm call.
class Writer {
  view = new DataView(new ArrayBuffer(64))
  pos = 0
  take(size: number) {
    const start = this.pos
    this.pos += size
    if (!Number.isSafeInteger(this.pos)) throw new RangeError("Input exceeds JS addressable memory")
    if (this.pos > this.view.byteLength) {
      const buf = new Uint8Array(Math.max(this.pos, this.view.byteLength * 2))
      buf.set(new Uint8Array(this.view.buffer))
      this.view = new DataView(buf.buffer)
    }
    return start
  }
  bytes() { return new Uint8Array(this.view.buffer, 0, this.pos) }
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

const scalar = <T>(size: number, cast: (x: unknown) => T,
  put: (v: DataView, i: number, x: T) => void, get: (v: DataView, i: number) => T): Codec => ({
  write(w, x) { const val = cast(x), i = w.take(size); put(w.view, i, val) },
  read: r => get(r.view, r.take(size))
})

const int = <T extends number | bigint>(size: number, low: T, high: T,
  put: (v: DataView, i: number, x: T) => void, get: (v: DataView, i: number) => T) =>
  scalar(size, x => {
    const ok = typeof low === "bigint"
      ? typeof x === "bigint" && x >= low && x <= (high as bigint)
      : typeof x === "number" && Number.isInteger(x) && x >= (low as number) && x <= (high as number)
    if (ok) return x as T
    throw new RangeError(`Expected integer in [${low}, ${high}]`)
  }, put, get)

const i64 = int<bigint>(8, -(1n << 63n), (1n << 63n) - 1n, (v, i, x) => v.setBigInt64(i, x, true), (v, i) => v.getBigInt64(i, true))
const u32 = int<number>(4, 0, 0xffff_ffff, (v, i, x) => v.setUint32(i, x, true), (v, i) => v.getUint32(i, true))
const u8 = int<number>(1, 0, 255, (v, i, x) => v.setUint8(i, x), (v, i) => v.getUint8(i))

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
const encoder = new TextEncoder()
const bool: Codec = {
  write(w, x) { expect(typeof x === "boolean", "boolean"); u8.write(w, Number(x)) },
  read(r) { const tag = u8.read(r) as number; expect(tag <= 1, "boolean tag"); return tag === 1 }
}

const primitive = new Map<string, Codec>([
  ["Bytes", bytes],
  ["Unit", { write: (_, x) => expect(x === undefined, "undefined"), read: () => undefined }],
  ["Bool", bool], ["Int", i64], ["Int64", i64], ["Bits32", u32], ["Bits8", u8],
  ["Bits64", int<bigint>(8, 0n, (1n << 64n) - 1n, (v, i, x) => v.setBigUint64(i, x, true), (v, i) => v.getBigUint64(i, true))],
  ["Int8", int<number>(1, -128, 127, (v, i, x) => v.setInt8(i, x), (v, i) => v.getInt8(i))],
  ["Bits16", int<number>(2, 0, 65535, (v, i, x) => v.setUint16(i, x, true), (v, i) => v.getUint16(i, true))],
  ["Int16", int<number>(2, -32768, 32767, (v, i, x) => v.setInt16(i, x, true), (v, i) => v.getInt16(i, true))],
  ["Int32", int<number>(4, -2147483648, 2147483647, (v, i, x) => v.setInt32(i, x, true), (v, i) => v.getInt32(i, true))],
  ["Double", scalar(8, x => { expect(typeof x === "number", "double"); return x },
    (v, i, x) => v.setFloat64(i, x, true), (v, i) => v.getFloat64(i, true))],
  ["String", {
    write(w, x) {
      if (typeof x !== "string" || !x.isWellFormed()) throw new TypeError("Expected Unicode string")
      bytes.write(w, encoder.encode(x))
    },
    read: r => utf8.decode(bytes.read(r) as Uint8Array)
  }]
])

function field(x: unknown, name: string) {
  if (x === null || typeof x !== "object" || !Object.hasOwn(x, name)) throw new TypeError("Missing field " + name)
  return (x as Record<string, unknown>)[name]
}

export function codecs(c: Contract) {
  const named = new Map<string, Codec>(primitive)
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
    const item = shape(s.maybe)
    return {
      write(w, x) {
        const tag = field(x, "_tag")
        expect(tag === "Nothing" || tag === "Just", "Nothing or Just")
        bool.write(w, tag === "Just")
        if (tag === "Just") item.write(w, field(x, "value"))
      },
      read: r => bool.read(r) ? { _tag: "Just", value: item.read(r) } : { _tag: "Nothing" }
    }
  }

  function data(d: Definition): Codec {
    const tagged = !isRecord(d)
    const variants = d.constructors.map(ctor => ({
      name: ctor.name, slots: ctor.fields.map((f: Field) => ({ name: f.name, codec: shape(f.type) }))
    }))
    return {
      write(w, x) {
        const tag = tagged ? field(x, "_tag") : null
        const n = tagged ? variants.findIndex(v => v.name === tag) : 0
        const variant = variants[n]
        if (!variant) throw new TypeError(`Unknown constructor for ${d.name}`)
        if (tagged) u32.write(w, n)
        for (const { name, codec } of variant.slots) codec.write(w, field(x, name))
      },
      read(r) {
        const variant = variants[tagged ? (u32.read(r) as number) : 0]
        if (!variant) throw new TypeError(`Unknown constructor for ${d.name}`)
        const result = Object.fromEntries(variant.slots.map(f => [f.name, f.codec.read(r)]))
        if (tagged) result["_tag"] = variant.name
        return result
      }
    }
  }

  for (const d of c.types) {
    if (named.has(d.name)) throw new TypeError("Reserved wire type " + d.name)
    named.set(d.name, { write: (w, x) => named.get(d.name)!.write(w, x), read: r => named.get(d.name)!.read(r) })
  }
  for (const d of c.types) named.set(d.name, data(d))
  return c.operations.map(op => {
    const args = op.args.map(a => shape(a.type)), result = shape(op.result)
    const refusal = op.failure === undefined ? undefined : shape(op.failure)
    return {
      id: op.id, name: op.name,
      encode(xs: readonly unknown[]) {
        expect(xs.length === args.length, `${args.length} arguments for ${op.name}`)
        const w = new Writer()
        for (const [i, codec] of args.entries()) codec.write(w, xs[i])
        return w.bytes()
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
