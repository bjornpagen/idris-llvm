// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import { readFile } from "node:fs/promises"
import { fetchAsset, loader } from "./browser.js"
export type { ModuleLoadError } from "./browser.js"

export const load = loader((url, signal) =>
  url.protocol === "file:" ? readFile(url, { signal }) : fetchAsset(url, signal))
