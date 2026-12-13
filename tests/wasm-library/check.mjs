// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

const source = name => fileURLToPath(new URL(name + '.idr', import.meta.url))
const root = resolve(source('Admit'), '../../..')
const [front = join(root, 'compiler/front/build/exec/idris-llvm-front'),
       emit = join(root, 'compiler/uop/build/exec/idris-llvm'),
       prefix = join(root, 'build/idris2')] = process.argv.slice(2)
const target = 'wasm64-unknown-unknown'
const scratch = mkdtempSync(join(tmpdir(), 'wasm-library-'))
const uir = join(scratch, 'library.uir')
const wasm = join(scratch, 'library.wasm')
const options = { cwd: scratch, stdio: 'pipe', timeout: 30000 }
const build = () => execFileSync(emit, ['--target', target, uir, '-o', wasm], options)
function library(name, ...args) {
  execFileSync(front, ['--prefix', prefix, '--target', target, ...args, '--library', source(name), '-o', uir], options)
  build()
  return new WebAssembly.Module(readFileSync(wasm))
}

// Search the boundary where SIMD prefixes end, UTF-8 sequences straddle
// a block and growing linear memory invalidates the previous view.
function search(api) {
  const text = bytes => {
    const prefix = Buffer.alloc(4)
    prefix.writeUInt32LE(bytes.length)
    return Buffer.concat([prefix, bytes])
  }
  let stale = 0
  function call(payload, expected, result) {
    const h = api.begin(0, BigInt(payload.length))
    assert.notEqual(h, 0)
    assert.equal(api.begin(0, 0n), 0)
    assert.equal(api.input(stale), 0n)
    assert.equal(api.run(stale), 2)
    api.end(stale)
    const at = api.input(h)
    assert.ok(at > 0)
    new Uint8Array(api.memory.buffer, Number(at), payload.length).set(payload)
    assert.equal(api.run(h), expected)
    assert.equal(api.input(h), 0n)
    assert.equal(api.run(h), 2)
    if (result) {
      assert.ok(api.output(h) > 0)
      assert.deepEqual(Buffer.from(api.memory.buffer, Number(api.output(h)), Number(api.length(h))), result)
    } else {
      assert.equal(api.output(h), 0n)
      assert.equal(api.length(h), 0n)
    }
    api.end(h)
    assert.equal(api.output(h), 0n)
    assert.equal(api.length(h), 0n)
    stale = h
  }
  assert.equal(typeof api.memory.grow(0n), 'bigint')
  assert.equal(api.begin(1, 0n), 0)
  assert.equal(api.begin(0, -1n), 0)
  for (const n of [...Array(49).keys(), 65535, 65536]) {
    const block = Buffer.alloc(n, 97)
    for (const suffix of ['', '\0', 'é', '向', '𝄞']) {
      const wanted = text(Buffer.concat([block, Buffer.from(suffix)]))
      for (const enabled of [0, 1]) {
        for (const login of [wanted, text(Buffer.concat([block, Buffer.of(98)]))]) {
          const bytes = Buffer.concat([Buffer.of(enabled), wanted, login])
          call(bytes, enabled && wanted.equals(login) ? 0 : 1, wanted)
          call(bytes.subarray(0, -1), 2)
          call(Buffer.concat([bytes, Buffer.of(0)]), 2)
          bytes[0] = 2
          call(bytes, 2)
        }
      }
    }
    for (const suffix of ['80', 'c080', 'eda080', 'f4908080', 'f09d84']) {
      const bad = text(Buffer.concat([block, Buffer.from(suffix, 'hex')]))
      call(Buffer.concat([Buffer.of(1), bad, bad]), 2)
    }
  }
}


// Packed bytes are opaque. Only explicit text reads validate UTF-8.
function packed(api) {
  const word = n => {
    const x = Buffer.alloc(4)
    x.writeUInt32LE(n)
    return x
  }
  const blob = bytes => Buffer.concat([word(bytes.length), bytes])
  function sample(bytes, refusal = 0) {
    const payload = blob(bytes)
    for (const [id, status, answer] of [[0, 0, payload], [1, Number(refusal !== 0), refusal ? word(refusal) : bytes]]) {
      const h = api.begin(id, BigInt(payload.length))
      assert.notEqual(h, 0)
      new Uint8Array(api.memory.buffer, Number(api.input(h)), payload.length).set(payload)
      assert.equal(api.run(h), status)
      assert.deepEqual(Buffer.from(api.memory.buffer, Number(api.output(h)), Number(api.length(h))), answer)
      api.end(h)
    }
  }
  for (let n = 0; n <= 33; n++) {
    const ascii = Buffer.alloc(n, 97)
    for (const tail of ['\0', 'é', '文', '🦀']) {
      sample(blob(Buffer.concat([ascii, Buffer.from(tail)])))
    }
    for (const hex of ['80', 'c080', 'eda080', 'f4908080', 'f09d84']) {
      sample(blob(Buffer.concat([ascii, Buffer.from(hex, 'hex')])), 2)
    }
  }
  sample(Buffer.alloc(3), 1)
  sample(word(5), 3)
  sample(Buffer.alloc(5), 4)
}

// Search mixed packed fields, pointer niches, dynamic variant tags and
// recursive shapes. Deep spines must not use the WebAssembly call stack.
function nested(api) {
  const word = n => {
    const x = Buffer.alloc(4)
    x.writeUInt32LE(n)
    return x
  }
  const cat = (...parts) => Buffer.concat(parts)
  function call(id, input, status, result) {
    const h = api.begin(id, BigInt(input.length))
    assert.notEqual(h, 0)
    new Uint8Array(api.memory.buffer, Number(api.input(h)), input.length).set(input)
    assert.equal(api.run(h), status)
    if (result) {
      assert.deepEqual(Buffer.from(api.memory.buffer, Number(api.output(h)), Number(api.length(h))), result)
    } else {
      assert.equal(api.output(h), 0n)
    }
    api.end(h)
  }
  const tip = word(0)
  for (const title of ['', 'α\0🦀', 'a'.repeat(65)]) {
    const text = cat(word(Buffer.byteLength(title)), Buffer.from(title))
    for (const enabled of [0, 1]) {
      for (const mode of [Buffer.of(0), ...[0, 1, 2].map(n => cat(Buffer.of(1), word(n)))]) {
        const leaf = cat(word(1), Buffer.of(enabled), text, mode, Buffer.of(0x7f, 0xee))
        const list = cat(word(3), tip, leaf, word(2), leaf, tip)
        call(0, leaf, enabled ? 0 : 1, enabled ? text : Buffer.of(0))
        call(1, list, 0, list)
        for (let i = 0; i < list.length; i++) call(1, list.subarray(0, i), 2)
      }
    }
  }
  for (const mode of [Buffer.of(2), cat(Buffer.of(1), word(3))]) {
    call(0, cat(word(1), Buffer.of(1), word(0), mode, Buffer.of(0, 0)), 2)
  }
  const depth = 16384
  const spine = cat(Buffer.alloc(4 * depth, word(2)), Buffer.alloc(4 * (depth + 1)))
  const list = cat(word(1), spine)
  call(0, spine, 1, Buffer.of(1))
  call(1, list, 0, list)
  // Each owned branch keeps a live leaf pending while releasing the right subtree.
  call(2, word(depth), 1, Buffer.of(1))
  call(2, word(0), 0, word(0))
}

// Adjacent powers test both edges of the immediate range, carry and
// normalization across limb boundaries, and cancellation to a small result.
function integers(api) {
  function call(id, payload) {
    const h = api.begin(id, BigInt(payload.length))
    assert.notEqual(h, 0)
    new Uint8Array(api.memory.buffer, Number(api.input(h)), payload.length).set(payload)
    assert.equal(api.run(h), 0)
    const result = Buffer.from(new Uint8Array(api.memory.buffer, Number(api.output(h)), Number(api.length(h))))
    api.end(h)
    return result
  }
  const limit = 1n << 63n
  for (const offset of [0n, 1n, limit - 1n, limit, 2n * limit - 1n]) {
    const n = Buffer.alloc(8)
    n.writeBigUInt64LE(offset)
    assert.equal(call(0, n).readBigUInt64LE(), offset === 0n ? 0n : offset - 1n)
    for (const power of [0, 1, 61, 62, 63, 64, 65, 127, 128, 129, 512]) {
      for (const start of [-limit, -1n, 0n, 1n, limit - 1n]) {
        const input = Buffer.alloc(18)
        input.writeUInt16LE(power)
        input.writeBigInt64LE(start, 2)
        input.writeBigUInt64LE(offset, 10)
        const out = call(1, input)
        assert.equal(out.readUInt32LE(), out.length - 4)
        assert.equal(out.toString('utf8', 4), String((start << BigInt(power)) - offset))
      }
    }
  }
}

try {
  packed(new WebAssembly.Instance(library('Bytes', '-p', 'idris-array')).exports)
  nested(new WebAssembly.Instance(library('Nested')).exports)
  integers(new WebAssembly.Instance(library('Integers')).exports)
  const mod = library('Admit')
  assert.deepEqual(WebAssembly.Module.imports(mod), [])
  assert.deepEqual(WebAssembly.Module.exports(mod).map(e => e.name).sort(),
    ['begin', 'end', 'input', 'length', 'memory', 'output', 'run'])
  const sections = WebAssembly.Module.customSections(mod, 'idris2ts')
  assert.equal(sections.length, 1)
  const contract = Buffer.from(sections[0])
  assert.deepEqual(contract.subarray(0, 6), Buffer.from('IDRC\x01\x00'))
  const envelope = readFileSync(uir)
  const start = envelope.indexOf(contract)
  assert.ok(start >= 6)
  search(new WebAssembly.Instance(mod).exports)
  rmSync(wasm)
  const end = start + contract.length
  for (const rejected of [envelope.subarray(end), envelope.subarray(0, start), envelope.subarray(0, -1)]) {
    writeFileSync(uir, rejected)
    assert.throws(build, error => error.status > 0 && error.signal == null)
    assert.equal(existsSync(wasm), false)
  }

  // Admit ends with a String result, a String failure and no named types.
  const reply = Buffer.of(12, 1, 12, 0)
  assert.deepEqual(contract.subarray(-reply.length), reply)
  envelope[end - reply.length] = 3 // Change only the success type to Int8.
  writeFileSync(uir, envelope)
  assert.throws(build, error => error.status === 1 &&
    error.stderr.includes('contract expects i8, operation has str'))
  assert.equal(existsSync(wasm), false)
} finally {
  rmSync(scratch, { recursive: true, force: true })
}
