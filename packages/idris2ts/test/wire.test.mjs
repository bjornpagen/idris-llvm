// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import { test } from "node:test"
import assert from "node:assert/strict"
import { createHash } from "node:crypto"
import * as Effect from "effect/Effect"
import { loader } from "../dist/host.js"
import { positions } from "../dist/project.js"
import { codecs } from "../dist/wire.js"

function codec(type, types = []) {
  const arg = { name: "arg", type }
  const op = { name: "probe", id: 0, args: [arg], result: type, failure: type }
  return codecs({ module: "Wire", operations: [op], types, dependencies: [] })[0]
}

const view = data => new DataView(data.buffer, data.byteOffset, data.length)
function check(op, value, expected) {
  const data = op.encode([value])
  assert.deepEqual([...data], [...expected])
  for (const status of [0, 1]) {
    assert.deepEqual(op.decode(status, view(data)), { refused: status === 1, value })
    for (let i = 0; i < data.length; ++i)
      assert.throws(() => op.decode(status, view(data.subarray(0, i))))
    assert.throws(() => op.decode(status, view(Uint8Array.of(...data, 0))))
  }
}

test("each signed and unsigned width agrees with independent little endian bytes", () => {
  for (const bits of [8, 16, 32, 64]) for (const signed of [false, true]) {
    const op = codec((signed ? "Int" : "Bits") + bits)
    const top = 1n << BigInt(bits - Number(signed))
    const bottom = signed ? -top : 0n
    const cast = bits === 64 ? BigInt : Number
    const byte = (n, i) => Number((n >> BigInt(i * 8)) & 255n)
    const values = bits === 8 ? Array.from({ length: 256 }, (_, i) => bottom + BigInt(i)) :
      [bottom, bottom + 1n, 0n, 1n, top / 2n, top - 2n, top - 1n]
    for (const n of values) check(op, cast(n), Array.from({ length: bits / 8 }, (_, i) => byte(n, i)))
    for (const n of [cast(top), cast(bottom - 1n), NaN, 0.5, true, "0", bits === 64 ? 0 : 0n])
      assert.throws(() => op.encode([n]))
  }
  check(codec("Double"), -0, [0, 0, 0, 0, 0, 0, 0, 128])
})

test("packed buffers and byte lists have the same payload and retain disjoint storage", () => {
  for (const shape of ["Bytes", { list: "Bits8" }]) {
    const op = codec(shape)
    const value = Uint8Array.of(0, 42, 255)
    check(op, value, [3, 0, 0, 0, 0, 42, 255])
    const encoded = op.encode([value])
    const decoded = op.decode(0, view(encoded)).value
    encoded.fill(0)
    assert.deepEqual(decoded, value)
    assert.throws(() => op.encode([[0, 42, 255]]), /Uint8Array/)
  }
})

test("text preserves bytes, lengths, BOM, NUL and non-BMP characters", () => {
  const op = codec("String")
  for (const text of ["", "a", "\ufeff\0🤔\n", "λ".repeat(35)]) {
    const utf8 = Buffer.from(text)
    check(op, text, [utf8.length, 0, 0, 0, ...utf8])
  }
  assert.throws(() => op.encode(["\ud800"]))
  assert.throws(() => op.decode(0, view(Uint8Array.of(1, 0, 0, 0, 0xff))))
})

test("recursive variants occupy wire order and decoded data owns its storage", () => {
  const type = "Wire.Tree"
  const op = codec(type, [{ name: type, constructors: [
    { name: "Leaf", fields: [{ name: "data", type: { list: "Bits8" } }] },
    { name: "Branch", fields: [{ name: "children", type: { list: type } }] }
  ] }])
  const value = { _tag: "Branch", children: [{ _tag: "Leaf", data: Uint8Array.of(1, 5) }] }
  const bytes = [1,0,0,0, 1,0,0,0, 0,0,0,0, 2,0,0,0, 1,5]
  check(op, value, bytes)
  const data = Uint8Array.from(bytes)
  const retained = op.decode(0, view(data)).value
  data.fill(255)
  assert.deepEqual(retained, value)
  assert.throws(() => op.decode(0, view(data)))
})

test("source positions count scalar columns, UTF-8 bytes and UTF-16 code units separately", () => {
  for (const prefix of ["", "αβ", "🥝", "🍏\nμ", "\r\n🥚🦆"]) {
    const source = prefix + "sample"
    const lines = prefix.split("\n")
    const line = lines.length - 1
    const column = [...lines.at(-1)].length
    for (const encoding of ["utf-8", "utf-16"]) {
      const pos = positions(source, encoding)
      const span = { line, column, endLine: line, endColumn: column + 6 }
      const start = encoding === "utf-8" ? Buffer.byteLength(prefix) : prefix.length
      assert.deepEqual(pos.range(span), { start, length: 6 })
      assert.ok(pos.exact(span, "sample"))
    }
  }
})

test("acquisition is lazy and invalid bytes fail through ModuleLoadError", async () => {
  let reads = 0
  const emptyHash = createHash("sha256").digest("hex")
  const lib = loader(async () => { reads++; return new ArrayBuffer(0) })("https://test.invalid/X.idr.js", emptyHash, emptyHash)
  const open = Effect.flip(Effect.scoped(lib.open))
  assert.equal(reads, 0)
  for (let i = 1; i <= 2; ++i) {
    const error = await Effect.runPromise(open)
    assert.equal(error._tag, "ModuleLoadError")
    assert.match(error.detail, /CompileError/)
    assert.equal(reads, i)
  }
})
