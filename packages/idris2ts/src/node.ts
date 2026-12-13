// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import { readFile } from "node:fs/promises"
import { fetchAsset, loader } from "./host.js"
export type { ModuleLoadError } from "./host.js"

export const load = loader(async (url, signal) => {
  if (url.protocol !== "file:") return fetchAsset(url, signal)
  const bytes = await readFile(url, { signal })
  return bytes.buffer.slice(bytes.byteOffset, bytes.byteOffset + bytes.length)
})
