// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import * as Effect from "effect/Effect"
import type * as Scope from "effect/Scope"
import { parseSection, section } from "./contract.js"
import { codecs } from "./wire.js"

export type ModuleLoadError = { readonly _tag: "ModuleLoadError"; readonly detail: string }
type Service = Readonly<Record<string, (...xs: unknown[]) => Effect.Effect<unknown, unknown>>>
type Operation = ReturnType<typeof codecs>[number]
type Source = (asset: URL, signal: AbortSignal) => Promise<ArrayBuffer>

export const fetchAsset: Source = async (url, signal) => {
  const res = await fetch(url, { signal })
  if (!res.ok) throw new Error(`Failed to load ${url} (HTTP ${res.status})`)
  return res.arrayBuffer()
}

function bind(instance: WebAssembly.Instance) {
  const exports = instance.exports
  const memory = exports["memory"]
  if (!(memory instanceof WebAssembly.Memory)) throw new TypeError("Missing Idris memory")
  // Memory64 accepts a bigint delta. Probe before borrowing any views.
  if (typeof Reflect.apply(memory.grow, memory, [0n]) !== "bigint")
    throw new TypeError("Idris requires Memory64")
  function entry(name: string, arity = 1) {
    const fn = exports[name]
    if (typeof fn !== "function" || fn.length !== arity) throw new TypeError("Invalid Idris entry " + name)
    return (...xs: (number | bigint)[]): unknown => fn(...xs)
  }
  return {
    memory, begin: entry("begin", 2), input: entry("input"), run: entry("run"),
    output: entry("output"), length: entry("length"), end: entry("end")
  }
}

function size(value: unknown) {
  if (typeof value !== "bigint" || value < 0n || value > BigInt(Number.MAX_SAFE_INTEGER))
    throw new RangeError("Memory64 extent exceeds JS addressable memory")
  return Number(value)
}

function invoke(abi: ReturnType<typeof bind>, op: Operation, bytes: Uint8Array) {
  const handle = abi.begin(op.id, BigInt(bytes.length))
  if (typeof handle !== "number" || handle === 0) throw new Error("Idris refused the call context")
  // Every export can grow memory. Acquire a view only after the final call
  // that computes its bounds, and let no caller retain the view.
  const input = size(abi.input(handle))
  if (input === 0) throw new Error("Invalid Idris input region")
  new Uint8Array(abi.memory.buffer, input, bytes.length).set(bytes)
  const status = abi.run(handle)
  if (status !== 0 && status !== 1) {
    abi.end(handle)
    throw new Error(`${op.name}: ${status === 3 ? "insufficient memory" : "invalid transport"}`)
  }
  const output = size(abi.output(handle))
  const length = size(abi.length(handle))
  if (output === 0 && length > 0) throw new Error("Invalid Idris output region")
  const answer = op.decode(status, new DataView(abi.memory.buffer, output, length))
  abi.end(handle)
  return answer
}

function acquire(abi: ReturnType<typeof bind>, operations: readonly Operation[]) {
  let live: typeof abi | null = abi
  function operation(op: Operation) {
    return (...xs: unknown[]) => Effect.suspend(() => {
      const input = op.encode(xs)
      // Encoding may call a JS getter. This is the final lifetime boundary
      // before a synchronous call on an instance with no imported callbacks.
      if (live === null) return Effect.die(new Error("Idris instance is closed"))
      try {
        const response = invoke(live, op, input)
        return response.refused ? Effect.fail(response.value) : Effect.succeed(response.value)
      } catch (error) {
        // A trapped instance owns all its memory. Never re-enter it for cleanup.
        live = null
        return Effect.die(error)
      }
    })
  }
  return {
    service: Object.freeze(Object.fromEntries(operations.map(op => [op.name, operation(op)]))),
    close: Effect.sync(() => { live = null })
  }
}

async function verify(bytes: ArrayBuffer, expected: string, label: string) {
  const hash = await crypto.subtle.digest("SHA-256", bytes)
  const actual = Array.from(new Uint8Array(hash), b => b.toString(16).padStart(2, "0")).join("")
  if (expected !== actual) throw new Error(`Idris ${label} mismatch`)
}

export function loader(read: Source) {
  const failure = (error: unknown): ModuleLoadError => ({ _tag: "ModuleLoadError", detail: String(error) })
  return (url: string, imageHash: string, contractHash: string): {
    readonly open: Effect.Effect<Service, ModuleLoadError, Scope.Scope>
  } => {
    // Cache successful validation for this immutable import. Concurrent cold
    // acquisitions keep their own cancellation signals and independent reads.
    let instantiate: (() => ReturnType<typeof acquire>) | undefined
    const initialize = Effect.tryPromise({
      try: async signal => {
        const asset = new URL(url)
        if (!asset.pathname.endsWith(".idr.js")) throw new TypeError("Expected an Idris loader URL")
        asset.pathname = asset.pathname.replace(/\.idr\.js$/, ".idr.wasm")
        // Keep the bytes private from the reader across both async operations.
        const image = new Uint8Array(await read(asset, signal)).slice().buffer
        await verify(image, imageHash, "Wasm image")
        signal.throwIfAborted()
        const module = await WebAssembly.compile(image)
        const bytes = section(module)
        await verify(bytes, contractHash, "export contract")
        const operations = codecs(parseSection(bytes))
        signal.throwIfAborted()
        const create = () => acquire(bind(new WebAssembly.Instance(module)), operations)
        const first = create()
        instantiate = create
        return first
      },
      catch: failure
    })
    const fresh = Effect.suspend(() => instantiate ? Effect.try({ try: instantiate, catch: failure }) : initialize)
    const scoped = Effect.acquireRelease(fresh, resource => resource.close, { interruptible: true })
    return Object.freeze({ open: Effect.map(scoped, resource => resource.service) })
  }
}
