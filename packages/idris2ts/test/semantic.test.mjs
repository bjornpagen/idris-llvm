// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import assert from "node:assert/strict"
import { test } from "node:test"
import { writeFileSync } from "node:fs"
import { join } from "node:path"
import { parseSection } from "../dist/contract.js"
import { declaration, reflect } from "../dist/semantic.js"
import { fixture } from "./project.mjs"

test("TypeScript resolves Effect, re-exports and concretely substituted fields", async t => {
  const dir = fixture(t)
  const file = join(dir, "index.ts")
  const config = join(dir, "tsconfig.json")
  writeFileSync(config, JSON.stringify({
    compilerOptions: { module: "nodenext", strict: true, skipLibCheck: true }, files: ["index.ts"]
  }))
  writeFileSync(file, 'export { normalize as title, callback, overloaded, masked, unbound } from "./source.js"')
  writeFileSync(join(dir, "source.ts"), `
    import type { Effect as Action } from "effect/Effect"
    type Box<T> = { readonly value: T }
    type Fault = { readonly _tag: "Empty" } | { readonly _tag: "Long"; readonly size: number }
    type Request<T> = Action<Box<T>, Fault, never>
    export declare function normalize(data: string, trim: boolean): Request<string>
    export declare function callback(fn: () => number): number
    export declare function overloaded(a: string): string
    export declare function overloaded(a: number): number
    export declare function unbound(a: string): Action<string, never, "Database">
    interface Effect<A, E, R> { readonly value: A }
    export declare function masked(a: string): Effect<number, never, never>
  `)
  const read = name => reflect(config, file, "Api", [name])
  const c = await read("title")
  const [op] = c.operations
  assert.equal(op.host, "effect")
  assert.deepEqual(op.args.map(a => a.type), ["String", "Bool"])
  const success = c.types.find(d => d.name === op.result)
  const error = c.types.find(d => d.name === op.failure)
  assert.deepEqual(success.constructors[0].fields, [{ name: "value", type: "String" }])
  assert.deepEqual(new Set(error.constructors.map(ctor => ctor.name)), new Set(["Empty", "Long"]))
  const bytes = declaration(c)
  assert.deepEqual([...bytes.subarray(0, 6)], [73, 68, 82, 67, 1, 3])
  assert.throws(() => parseSection(bytes.buffer), /unexpected product kind/)
  for (const name of ["callback", "overloaded", "masked", "unbound"]) {
    await assert.rejects(read(name), new RegExp(name + ".*closed declaration"))
  }
})
