// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
import { createRequire } from "node:module"
import { dirname } from "node:path"
import { pathToFileURL } from "node:url"
import type * as TS from "typescript/sync"
import { scalars, type Definition, type Field, type Operation, type Shape } from "./contract.js"

type Declaration = Operation & { host: "pure" | "effect" }
type Interface = { module: string; operations: Declaration[]; types: Definition[] }

// A declaration never confers execution authority. Kind 3 cannot be accepted
// by either the editor or the Wasm runtime.
export function declaration(c: Interface) {
  const bytes = [73, 68, 82, 67, 1, 3]
  function u32(n: number) {
    if (!Number.isSafeInteger(n) || n < 0 || n > 0xffff_ffff) throw new RangeError("Expected u32")
    while (n >= 128) {
      bytes.push((n & 127) | 128)
      n >>>= 7
    }
    bytes.push(n)
  }
  function text(s: string) {
    const buf = Buffer.from(s)
    u32(buf.length)
    for (const b of buf) bytes.push(b)
  }
  function shape(s: Shape): void {
    if (typeof s !== "string") {
      if ("list" in s) { bytes.push(13); return shape(s.list) }
      bytes.push(14)
      return shape(s.maybe)
    }
    const n = scalars.indexOf(s)
    if (n >= 0) bytes.push(n)
    else { bytes.push(15); text(s) }
  }
  function fields(xs: readonly Field[]) {
    u32(xs.length)
    for (const f of xs) { text(f.name); shape(f.type) }
  }
  text(c.module)
  u32(c.operations.length)
  for (const op of c.operations) {
    text(op.name)
    u32(op.id)
    fields(op.args)
    shape(op.result)
    bytes.push(Number(op.failure !== undefined))
    if (op.failure !== undefined) shape(op.failure)
    bytes.push(op.host === "effect" ? 1 : 0)
  }
  u32(c.types.length)
  for (const d of c.types) {
    text(d.name)
    u32(d.constructors.length)
    for (const ctor of d.constructors) { text(ctor.name); fields(ctor.fields) }
  }
  return Uint8Array.from(bytes)
}

// Resolve TypeScript in the caller's project. Publication and ordinary Idris
// imports never load another TypeScript API or enable external mapper code.
export async function reflect(config: string, file: string, module: string, names: string[]): Promise<Interface> {
  if (!/^(?:[A-Z][A-Za-z0-9_]*\.)*[A-Z][A-Za-z0-9_]*$/.test(module)) throw new Error("Expected an Idris module name")
  if (!names.length || new Set(names).size !== names.length) throw new Error("Select distinct operation names")
  const require = createRequire(config)
  const ts: typeof TS = await import(pathToFileURL(require.resolve("typescript/sync")).href)
  const ast: typeof import("typescript/ast/is") = await import(pathToFileURL(require.resolve("typescript/ast/is")).href)
  const api = new ts.API({ cwd: dirname(config), runExternalCode: false })
  try {
    const snapshot = api.createSnapshot({ openProjects: [config] })
    try {
      const project = snapshot.getConfiguredProject(config)
      if (!project) throw new Error(`Cannot open ${config}`)
      const { program, checker } = project
      const options = program.getCompilerOptions()
      if (!(options.strictNullChecks ?? options.strict))
        throw new Error(`${config}: enable strictNullChecks to retain null and undefined`)
      const errors = [...program.getConfigFileParsingDiagnostics(), ...program.getSyntacticDiagnostics(),
        ...program.getSemanticDiagnostics()].filter(d => d.category === ts.DiagnosticCategory.Error)
      if (errors.length) throw new Error(ts.formatDiagnostics(errors, program))
      const source = checker.getSymbolOfSourceFile(file)
      if (!source) throw new Error(`No module for ${file} in ${config}`)
      const exports = checker.getExportsOfModule(source)
      const types: Definition[] = []
      const seen = new Map<number, string>()
      const used = new Set<string>()
      const F = ts.TypeFlags
      function reject(path: string, why: string): never {
        throw new Error(`${file} ${path}: ${why}. Select a closed declaration with explicit codecs.`)
      }
      function field(path: string, prop: TS.Symbol): Field {
        const at = path + "." + prop.name
        if (prop.flags & ts.SymbolFlags.Optional) reject(at, "optional field")
        if (!/^[a-z][A-Za-z0-9_]*$/.test(prop.name)) reject(at, "expected an Idris field name")
        return { name: prop.name, type: shape(at, checker.getTypeOfSymbol(prop)) }
      }
      function shape(path: string, type: TS.Type): Shape {
        if (type.flags & F.Boolean) return "Bool"
        if (type.flags === F.String) return "String"
        if (type.flags === F.Number) return "Double"
        if (type.flags === F.Void) return "Unit"
        if (type.isTypeReference() && checker.isArrayType(type) && !type.isTupleType()) {
          const [element] = checker.getTypeArguments(type)
          if (!element) return reject(path, "missing array element")
          return { list: shape(path + "[]", element) }
        }
        const known = seen.get(type.id)
        if (known) return known
        const label = type.getAliasSymbol()?.name ?? type.getSymbol()?.name ?? ""
        const leaf = /^[A-Z][A-Za-z0-9_]*$/.test(label) ? label : "Value"
        let name = module + "." + leaf
        for (let n = 2; used.has(name); n++) name = module + "." + leaf + n
        used.add(name)
        seen.set(type.id, name)
        function variant(arm: TS.Type) {
          if (!arm.isObjectType() || arm.isTupleType() || arm.getIndexInfos().length ||
              arm.getCallSignatures().length || arm.getConstructSignatures().length)
            return reject(path, "unsupported " + checker.typeToString(arm))
          const tag = arm.getProperty("_tag")
          const fields = arm.getProperties().filter(p => p.name !== "_tag").map(p => field(path, p))
          if (tag) {
            const literal = checker.getTypeOfSymbol(tag)
            if (tag.flags & ts.SymbolFlags.Optional || !literal.isStringLiteralType() ||
                !/^[A-Z][A-Za-z0-9_]*$/.test(literal.value))
              return reject(path, "expected a required literal constructor tag")
            if (!type.isUnionType() && fields.length) return reject(path, "single tagged record requires an explicit codec")
            return { name: literal.value, fields }
          }
          if (type.isUnionType() || !fields.length) return reject(path, "expected a nonempty record or tagged union")
          return { name: "Mk" + name.split(".").at(-1), fields }
        }
        const [first, ...rest] = (type.isUnionType() ? type.getTypes() : [type]).map(variant)
        if (!first || new Set([first, ...rest].map(c => c.name)).size !== rest.length + 1)
          return reject(path, "missing or duplicate constructor tag")
        types.push({ name, constructors: [first, ...rest] })
        return name
      }
      function operation(name: string, id: number): Declaration {
        const exported = exports.find(s => s.name === name)
        if (!exported || !/^[a-z][A-Za-z0-9_]*$/.test(name)) return reject(name, "expected a named function")
        const symbol = exported.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(exported) : exported
        const [signature, overloaded] = checker.getTypeOfSymbol(symbol).getCallSignatures()
        if (!signature || overloaded || signature.getThisParameter() || signature.getTypeParameters().length)
          return reject(name, "expected one concrete call signature")
        const args = signature.getParameters().map(param => {
          const node = param.valueDeclaration?.resolve()
          if (!node || !ast.isParameterDeclaration(node) || ast.isRestParameter(node) || node.initializer || node.questionToken)
            return reject(name + "." + param.name, "expected a required parameter")
          return field(name, param)
        })
        const ret = signature.getReturnType()
        const sym = ret.getSymbol()
        if (ret.isTypeReference() && sym?.name === "Effect") {
          const peer = createRequire(file).resolve("effect/Effect").replace(/\.js$/, ".d.ts")
          const mod = checker.getSymbolOfSourceFile(peer)
          const effect = mod && checker.getExportsOfModule(mod).find(s => s.name === "Effect")
          if (!effect || sym.id !== effect.id) return reject(name, "unrecognized Effect package")
          const [value, failure, services] = checker.getTypeArguments(ret)
          if (!value || !failure || services?.flags !== F.Never) return reject(name, "unregistered Effect services")
          const result = shape(name + ".success", value)
          return {
            name, id, args, result, host: "effect",
            ...(failure.flags === F.Never ? {} : { failure: shape(name + ".failure", failure) })
          }
        }
        return { name, id, args, result: shape(name + ".result", ret), host: "pure" }
      }
      return { module, operations: names.map(operation), types }
    } finally {
      snapshot.dispose()
    }
  } finally {
    api.close()
  }
}
