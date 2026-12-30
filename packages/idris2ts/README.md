<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# idris2ts

TypeScript 7.1 content mapper and scoped Effect 4 host for Idris 2 libraries compiled to freestanding Wasm64+SIMD128.

## Setup & Usage

From the repository root run `./dev build`, then in `packages/idris2ts` run `pnpm install --frozen-lockfile && pnpm build`. Consume with `effect` (`4.0.0-rc.118` or `4.1.7`) and `typescript` (`7.1.1-rc`). Browser bundles resolve `dist/browser.js` without Node imports.

Configure `tsconfig.json` with `noEmit: true` for editing:

```json
{
  "contentMappers": [{ "package": "@idris-llvm/idris2ts", "extensions": [".idr"], "options": { "sourceDir": "src" } }]
}
```

Run `pnpm exec tsc --runExternalCode -p tsconfig.json`. Import `.idr` modules directly: each exports `{ open: Effect.Effect<Service, ModuleLoadError, Scope.Scope> }` where Idris `Either e a` maps to `Effect.Effect<a, e, never>`.

## Shipping & Verification

Extend `tsconfig.json` with `declaration: true`, `noEmit: false`, `rewriteRelativeImportExtensions: true`, and `outputExtensions: { ".idr": ".idr.js" }`, then run:

```sh
pnpm exec tsc --runExternalCode -p tsconfig.emit.json
pnpm exec idris2ts build src dist [-p package] src/Lib.idr
```

For Node dev without emit, call `register("src", "dist")` from `@idris-llvm/idris2ts/register` before importing callers.

`idris2ts` verifies SHA-256 digests of the Wasm image and `idris2ts` section, validates IDRC v1 contracts, and uses packed little-endian wire encoding (`Int`/`Int64`/`Bits64` -> `bigint`, `Int8..32`/`Bits8..32`/`Double` -> `number`, `String` -> UTF-8, `List Bits8`/`Linear.Packed` -> `Uint8Array`, `List a` -> `ReadonlyArray`, `Maybe a` -> `_tag: "Nothing"|"Just"`, records/tagged sums).

Run `./dev test --filter 'idris2ts*'` (set `CHROMIUM` for browser tests, `EFFECT_VERSION=4.1.7` for the alternate peer).
