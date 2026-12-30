// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import { registerHooks } from "node:module"
import { realpathSync } from "node:fs"
import { isAbsolute, join, relative, sep } from "node:path"
import { fileURLToPath, pathToFileURL } from "node:url"

function inside(root: string, file: string) {
  const name = relative(root, file)
  return name !== ".." && !name.startsWith(".." + sep) && !isAbsolute(name)
}

export function register(sourceDir: string, outDir: string) {
  const src = realpathSync(sourceDir), dist = realpathSync(outDir)
  return registerHooks({
    resolve(specifier, context, next) {
      const parent = context.parentURL
      if (parent?.startsWith("file:") && /^\.\.?\/[^?#]+\.idr$/.test(specifier) && inside(src, fileURLToPath(parent))) {
        const file = realpathSync(fileURLToPath(new URL(specifier, parent)))
        if (!inside(src, file)) throw new Error("Idris source outside registered directory")
        const js = realpathSync(join(dist, relative(src, file) + ".js"))
        if (!inside(dist, js)) throw new Error("Idris output outside registered directory")
        return next(pathToFileURL(js).href, context)
      }
      return next(specifier, context)
    }
  })
}
