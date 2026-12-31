<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# idris2ts

Import Idris libraries from TypeScript 7.1 and run them through Effect 4 on Node.js or in a browser with Wasm Memory64 and SIMD128.

## Build and test

Start in the repository root after [bootstrap](../../README.md#build-the-native-compiler). Use Node.js with Memory64 and TypeScript execution support, such as Node 26, and pnpm.

```sh
./dev self
unset IDRIS_LLVM_HOSTED
export IDRIS_LLVM_ROOT="$(pwd -P)"
(cd packages/idris2ts && pnpm install --frozen-lockfile && pnpm build)
```

The mapper and CLI use the stage 3 compiler, package prefix and runtime selected by `build/self/native.run`. Keep `IDRIS_LLVM_ROOT` set when working in another project. For the package tests, set `CHROMIUM` to a headless browser executable and run `./dev test --filter 'idris2ts*'` from the repository root. The optional `EFFECT_VERSION=4.1.7` consumer test needs that version in the pnpm store for offline installation.

## Use in a project

Install the built `@idris-llvm/idris2ts` package, `typescript@7.1.1-rc` and `effect@4.0.0-rc.118` or `effect@4.1.7`. See the [working configuration](test/project.mjs) for the `.idr` content mapper, source directory, package imports and output extensions.

```sh
pnpm exec tsc --runExternalCode -p tsconfig.json
pnpm exec tsc --runExternalCode -p tsconfig.emit.json
pnpm exec idris2ts build src dist src/Lib.idr
```

The first command checks the project. The next two emit TypeScript outputs and build the corresponding Wasm and JavaScript files. Add `-p PACKAGE` before the Idris filenames for each imported package. In Node, `register("src", "dist")` from `@idris-llvm/idris2ts/register` resolves source imports to those built files.

Each default export provides `open: Effect.Effect<Service, ModuleLoadError, Scope.Scope>`. An Idris `Either e a` becomes `Effect.Effect<a, e, never>`. The loader verifies SHA-256 digests of the Wasm image and its `idris2ts` section and checks the IDRC v1 contract. Browser bundles use `dist/browser.js` without Node imports.
