# idris2ts

A TypeScript 7.1 content mapper and a scoped Effect 4 host for Idris 2 libraries.
Idris owns exported names, argument order, data constructors and failure types.
The editor receives the current buffer. The release build compiles the same
library root into a freestanding Wasm module.

## Local build

Use a checkout with the front end, prelude and wasm64 backend built. From the
repository root, run

```sh
export IDRIS_LLVM_ROOT="$PWD"
cd packages/idris2ts
pnpm install --frozen-lockfile
pnpm build
pnpm pack
```

Install the local tarball in the consuming ESM project alongside TypeScript
7.1.1-rc and one supported Effect peer, either 4.0.0-rc.118 or 4.1.7. Use
Node 26 for development. The package picks a browser entry without Node
imports when resolved for the web.

## Direct imports

For example, place [Echo.idr](test/modules/Echo.idr) in `src`. A TypeScript
caller in that directory can write

```ts
import * as Effect from "effect/Effect"
import Echo from "./Echo.idr"

export const repeat = (text: string) => Effect.scoped(Effect.gen(function* () {
  const service = yield* Echo.open
  return yield* service.echo(text)
}))
```

Opening the module requires a scope and can fail with `ModuleLoadError`.
An Idris `Either e a` operation projects to `Effect.Effect<a, e, never>`.
A pure operation has no typed failure. Operations are lazy, run synchronously
inside the acquired instance and may be replayed. Each acquisition owns its
memory. A trap retires the instance. Using a service after scope exit is a
defect. While Wasm is executing, synchronous work cannot be preempted.
After the first successful open, the loader retains only the compiled module
and validated codecs. Failed loads can be retried. Hosts supplying precompiled
Wasm can pass a `WebAssembly.Module` and release digest directly to `load`.

Add the following top-level entry to the application tsconfig and retain its
ordinary compiler options. Keep `noEmit` enabled during development.

```json
{
  "contentMappers": [{
    "package": "@idris-llvm/idris2ts",
    "extensions": [".idr"],
    "options": { "sourceDir": "src" }
  }]
}
```

The optional mapper setting `compilerRoot` selects a checkout relative to the
config file. Otherwise the mapper uses `IDRIS_LLVM_ROOT`, then its monorepo
location. Add installed Idris package names via `options.packages`. Run
`pnpm exec tsc --runExternalCode -p tsconfig.json` in the trusted project.

The mapper keeps state per project. It checks each requested root from stdin
with a fresh frontend session and never starts LLVM. Saved Idris dependencies
are read from disk. TypeScript supplies just the requested buffer. When the
mapper has seen another dirty buffer in the dependency list it asks for a save.
Unseen unsaved dependencies cannot be checked consistently. Save them before
checking importers. Renames are safe only on exact verbatim spans.

## Shipping

An emit config can extend the ordinary config.

```json
{
  "extends": "./tsconfig.json",
  "compilerOptions": {
    "rootDir": "src",
    "outDir": "dist",
    "noEmit": false,
    "declaration": true,
    "rewriteRelativeImportExtensions": true
  },
  "contentMappers": [{
    "package": "@idris-llvm/idris2ts",
    "extensions": [".idr"],
    "options": { "sourceDir": "src" },
    "outputExtensions": { ".idr": ".idr.js" }
  }]
}
```

```sh
pnpm exec tsc --runExternalCode -p tsconfig.emit.json
pnpm exec idris2ts build src dist src/Echo.idr
```

Supply each additional source path on the command line. Place `-p <package>`
before the first path for each installed Idris package. TypeScript emits the
rewritten caller and `.idr.d.ts`. The build command calls the library frontend
and wasm64 backend with mandatory SIMD128, checks the digest in any sibling declaration, and writes
`.idr.wasm` plus a generic `.idr.js` loader. To supply loaders for assets already
compiled, run `idris2ts dist/Echo.idr.wasm`. Ship all three sibling files.
A consumer needs the host and its Effect peer, with no compiler or plugin.
Keep the Wasm files beside the loaders in browser deployments.

For development only, a Node entry may call
`register("src", "dist")` from `@idris-llvm/idris2ts/register` before importing
the caller. Its returned handle has `deregister()`. This resolves relative
`.idr` paths within the selected source tree to prebuilt artifacts.

## Binary boundary

IDRC version 1 contains the checked module, operations and named type graph.
The mapper hashes canonical release bytes after excluding editor coordinates
and dependencies. Loading verifies the SHA-256 digest of the single
`idris2ts` custom section before instantiation. IDRC uses canonical unsigned
LEB128 for counts, IDs, lengths and coordinates. Operation data uses packed
little-endian fields with fixed-width lengths.

| Idris | TypeScript | Operation data |
| --- | --- | --- |
| Int, Int64, Bits64 | bigint | 8 bytes with checked signedness |
| Int8–32, Bits8–32 | number | checked integer of the declared width |
| Double | number | IEEE binary64 |
| Bool, Unit | boolean, void | byte 0 or 1, empty |
| String | string | u32 byte length and strict UTF-8 |
| List Bits8 or Linear.Packed | Uint8Array | u32 byte length and owned bytes, distinct contract tags |
| List a | ReadonlyArray | u32 count and values |
| Maybe a | Nothing or Just | byte 0 or 1, then any payload |
| Single constructor with fields | readonly record | fields in declaration order |
| Other sums | union tagged by _tag | u32 constructor index and fields |

Each root can expose multiple operations sharing the same instance and type
graph. The checker verifies the interface before the Wasm backend processes
the reachable implementation. Verify both steps when adding an operation.

## Importing a TypeScript declaration

```sh
pnpm exec idris2ts inspect tsconfig.json src/names.ts Names normalize > names.idrc
```

This command uses the project's `typescript/sync` semantic client without
running external mappers. It resolves aliases, concrete substitutions and
the Effect symbol from the selected project's peer. The binary kind 3
declaration records the host mode after each operation, 0 for a pure
signature and 1 for an Effect with no service requirements. TypeScript
numbers map to Double. Ambiguous overloads, unbound services, callbacks,
open generics and unsupported data fail explicitly. The declaration supplies
type information only. A compiler reader and implementation are needed to
call a TS-owned operation from Idris.

## Verification

From this package with `IDRIS_LLVM_ROOT` set, run

```sh
timeout 60 pnpm test
timeout 120 pnpm run test:mapper
timeout 180 pnpm run test:wasm
CHROMIUM=/path/to/chrome timeout 180 pnpm run test:browser
```

The Wasm test installs local tarballs offline in an isolated consumer. Set
`EFFECT_VERSION=4.1.7` for the stable peer when it is in the pnpm store.
Set `TSC` to test a project's own TypeScript executable. The browser test
uses an ephemeral profile and a loopback HTTP server.
