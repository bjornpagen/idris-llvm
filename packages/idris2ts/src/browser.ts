// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import { fetchAsset, loader } from "./host.js"
export type { ModuleLoadError } from "./host.js"

export const load = loader(fetchAsset)
