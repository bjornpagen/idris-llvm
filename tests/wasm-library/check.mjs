// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The driver supplies calls as method numbers and payloads in hex.
// Report raw WebAssembly observations, including the handle transitions.
import { createReadStream, readFileSync, writeFileSync } from 'node:fs'
import { createInterface } from 'node:readline'

const mod = new WebAssembly.Module(readFileSync('library.wasm'))
const api = new WebAssembly.Instance(mod).exports
const probe = process.argv[2] === 'lifecycle'
if (probe) {
  const sections = WebAssembly.Module.customSections(mod, 'idris2ts')
  writeFileSync('section', Buffer.concat(sections.map(b => Buffer.from(b))))
  console.log(WebAssembly.Module.imports(mod).length, sections.length, typeof api.memory.grow(0n),
    api.begin(1, 0n), api.begin(0, -1n), ...WebAssembly.Module.exports(mod).map(e => e.name))
}

let stale = 0
for await (const line of createInterface({ input: createReadStream('calls') })) {
  const [id, hex] = line.split(' ')
  const payload = Buffer.from(hex, 'hex')
  const observations = []
  const h = api.begin(Number(id), BigInt(payload.length))
  if (probe) {
    observations.push(api.begin(0, 0n), api.input(stale), api.run(stale))
    api.end(stale)
  }
  const at = api.input(h)
  new Uint8Array(api.memory.buffer, Number(at), payload.length).set(payload)
  const status = api.run(h)
  if (probe) observations.push(api.input(h), api.run(h))
  const out = api.output(h), size = api.length(h)
  const result = Buffer.from(api.memory.buffer, Number(out), Number(size)).toString('hex')
  api.end(h)
  if (probe) observations.push(api.output(h), api.length(h))
  console.log([h, at, status, out, size, 'x' + result, ...observations].join(' '))
  stale = h
}
if (api.memory.grow(0n) > 128n) throw new Error('memory grew without bound')
