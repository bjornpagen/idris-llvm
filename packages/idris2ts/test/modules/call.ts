// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import * as Effect from "effect/Effect"
import type * as Scope from "effect/Scope"
import Lib from "./Lib.idr"
import Admit from "./Admit.idr"

export const measure = Effect.scoped(Effect.flatMap(Lib.open, api => api.measure(-8, 65535, 4294967295, 34n)))
export const echo = (text: string) => Effect.scoped(Effect.flatMap(Lib.open, api => api.echo(text)))
export const firstWord = (bytes: Uint8Array) => Effect.scoped(Effect.flatMap(Lib.open, api => api.firstWord(bytes)))
export const admit = (wanted: string, login: string) =>
  Effect.scoped(Effect.flatMap(Admit.open, api => api.admit(true, wanted, login)))
export const counters = Effect.scoped(Effect.gen(function* () {
  const api = yield* Lib.open
  const count = yield* api.tick(40n)
  return [yield* api.twice(count), yield* api.back(count), yield* Effect.flip(api.back(0n)), yield* api.label("ready")] as const
}))

type Equal<A, B> = (<T>() => T extends A ? 1 : 2) extends (<T>() => T extends B ? 1 : 2) ? true : false
type IsTrue<T extends true> = T
type Load = { readonly _tag: "ModuleLoadError"; readonly detail: string }
export type ScopeRequired = IsTrue<Equal<Effect.Services<typeof Lib.open>, Scope.Scope>>
export type ExactMeasure = IsTrue<Equal<typeof measure, Effect.Effect<bigint, Load, never>>>
export type ExactEcho = IsTrue<Equal<ReturnType<typeof echo>, Effect.Effect<string, Load, never>>>
export type ExactAdmit = IsTrue<Equal<ReturnType<typeof admit>, Effect.Effect<string, string | Load, never>>>
export type ExactCounters = IsTrue<Equal<typeof counters, Effect.Effect<readonly [bigint, bigint, number, string], bigint | number | Load, never>>>
export type ExactBytes = IsTrue<Equal<ReturnType<typeof firstWord>, Effect.Effect<number, string | Load, never>>>
