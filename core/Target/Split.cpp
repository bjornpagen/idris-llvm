// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The partition's bins taken out of the optimized program, each a module
// of its own: what a bin defines moves into it, and every other global its
// code names is copied into it (a constant it holds a copy of) or declared
// in it, where the mapper first meets the name, every reference of the
// bin's mapped to its own. So a bin's bitcode
// holds that bin alone, and reading it back costs the bin, where a bin read
// out of the whole program's bitcode read every symbol and constant of the
// program, which made the bins together the square of the program. It
// reads the partition and nothing of how the partition was made.

#include "idr/Support/Match.h"
#include "idr/Target/Target.h"

#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/Twine.h"
#include "llvm/IR/Comdat.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/DerivedTypes.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/GlobalAlias.h"
#include "llvm/IR/GlobalIFunc.h"
#include "llvm/IR/GlobalValue.h"
#include "llvm/IR/GlobalVariable.h"
#include "llvm/IR/Metadata.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Verifier.h"
#include "llvm/Support/Error.h"
#include "llvm/Support/raw_ostream.h"
#include "llvm/Transforms/Utils/ValueMapper.h"

#include <cassert>
#include <concepts>
#include <cstddef>
#include <memory>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

using namespace llvm;
using idr::target::byGlobalKind;
using idr::target::Partition;

namespace {

// A bin's references, mapped to its own symbols: what it moved maps to
// itself, and every other global its code names, through an operand, an
// initializer, an aliasee or a metadata node alike (a call's possible
// callees, which O3's CalledValuePropagation attaches; the inliner's
// history), to what the bin makes of it where the mapper first meets it
// (Materializer). A node that names none maps to itself, and a distinct one
// the bin reads is the bin's copy.
constexpr RemapFlags mapped = RF_IgnoreMissingLocals;

// What a bin makes of a global it does not define, made where the mapper
// first meets it, so the bin holds a copy or a declaration of exactly what
// its code names: `make` gives the copy of a constant the bin holds one of,
// or the declaration of what another bin, or no bin, defines. The mapper
// asks it of every value its map lacks; a local value, which a moved
// function keeps as it is, is no global and is left to the mapper.
template <class Make>
  requires std::invocable<Make &, GlobalValue &> &&
           std::convertible_to<std::invoke_result_t<Make &, GlobalValue &>, Value *>
class Materializer final : public ValueMaterializer {
public:
  explicit Materializer(Make make) : make(std::move(make)) {}

  Value *materialize(Value *value) override {
    auto *global = dyn_cast<GlobalValue>(value);
    return global ? make(*global) : nullptr;
  }

private:
  Make make;
};

// The declaration, in `into`, of `value`, which another bin or no bin
// defines: under its name and type, external, with what it says of itself
// beside its body (its attributes, calling convention, visibility,
// alignment, section), and never a body, a comdat or a personality. An
// alias or an ifunc is declared as what its value type is.
GlobalValue *declare(GlobalValue &value, Module &into) {
  return byGlobalKind(
      value,
      [&](Function &function) -> GlobalValue * {
        Function *declared =
            Function::Create(function.getFunctionType(), GlobalValue::ExternalLinkage,
                             function.getAddressSpace(), function.getName(), &into);
        declared->copyAttributesFrom(&function);
        declared->setPersonalityFn(nullptr);
        declared->setPrefixData(nullptr);
        declared->setPrologueData(nullptr);
        declared->setLinkage(GlobalValue::ExternalLinkage);
        return declared;
      },
      [&](GlobalVariable &variable) -> GlobalValue * {
        auto *declared = new GlobalVariable(into, variable.getValueType(), variable.isConstant(),
                                            GlobalValue::ExternalLinkage, nullptr,
                                            variable.getName(), nullptr,
                                            variable.getThreadLocalMode(),
                                            variable.getAddressSpace());
        declared->copyAttributesFrom(&variable);
        declared->setLinkage(GlobalValue::ExternalLinkage);
        return declared;
      },
      [&](const idr::OneOf<GlobalAlias, GlobalIFunc> auto &) -> GlobalValue * {
        GlobalValue *declared;
        if (auto *type = dyn_cast<FunctionType>(value.getValueType()))
          declared = Function::Create(type, GlobalValue::ExternalLinkage, value.getAddressSpace(),
                                      value.getName(), &into);
        else
          declared = new GlobalVariable(into, value.getValueType(), false,
                                        GlobalValue::ExternalLinkage, nullptr, value.getName(),
                                        nullptr, value.getThreadLocalMode(),
                                        value.getAddressSpace());
        declared->setVisibility(value.getVisibility());
        declared->setDSOLocal(value.isDSOLocal());
        return declared;
      });
}

// The copy, in `into`, of the constant `constant`, its initializer still
// the original's until the bin's references are mapped.
GlobalVariable *copy(GlobalVariable &constant, Module &into) {
  auto *copied = new GlobalVariable(into, constant.getValueType(), constant.isConstant(),
                                    constant.getLinkage(), constant.getInitializer(),
                                    constant.getName(), nullptr, constant.getThreadLocalMode(),
                                    constant.getAddressSpace());
  copied->copyAttributesFrom(&constant);
  return copied;
}

// `value`, defined by the bin, moved out of the program into `into`, with
// a comdat of `into`'s of the same name and kind as the one it had.
void move(GlobalValue &value, Module &into) {
  byGlobalKind(
      value,
      [&](Function &function) {
        function.removeFromParent();
        into.getFunctionList().push_back(&function);
      },
      [&](GlobalVariable &variable) {
        variable.removeFromParent();
        into.insertGlobalVariable(&variable);
      },
      [&](GlobalAlias &alias) {
        alias.removeFromParent();
        into.insertAlias(&alias);
      },
      [&](GlobalIFunc &ifunc) {
        ifunc.removeFromParent();
        into.insertIFunc(&ifunc);
      });
  if (auto *object = dyn_cast<GlobalObject>(&value))
    if (const Comdat *comdat = object->getComdat()) {
      Comdat *own = into.getOrInsertComdat(comdat->getName());
      own->setSelectionKind(comdat->getSelectionKind());
      object->setComdat(own);
    }
}

// What `value` names, mapped to the bin's own symbols by the bin's one
// mapper.
void remap(GlobalValue &value, ValueMapper &mapper) {
  byGlobalKind(
      value,
      [&](Function &function) {
        if (!function.isDeclaration())
          mapper.remapFunction(function);
      },
      [&](GlobalVariable &variable) {
        if (variable.hasInitializer())
          variable.setInitializer(mapper.mapConstant(*variable.getInitializer()));
        mapper.remapGlobalObjectMetadata(variable);
      },
      [&](GlobalAlias &alias) { alias.setAliasee(mapper.mapConstant(*alias.getAliasee())); },
      [&](GlobalIFunc &ifunc) { ifunc.setResolver(mapper.mapConstant(*ifunc.getResolver())); });
}

// What every bin's module shares with the program's: its target and its
// layout.
void share(const Module &program, Module &into) {
  into.setSourceFileName(program.getSourceFileName());
  into.setTargetTriple(program.getTargetTriple());
  into.setDataLayout(program.getDataLayout());
}

// The program's named metadata (its flags, its compile units), mapped by
// the bin's one mapper as CloneModule maps a clone's: the mapper gives a
// bin its own copy of each distinct node its code reaches, as a function's
// subprogram reaches its compile unit, so llvm.dbg.cu must name the copy
// the bin's subprograms name, which the one map gives it. Mapped once the
// bin's symbols are, so a node they reached is the copy they hold.
void mapNamed(const Module &program, Module &into, ValueMapper &mapper) {
  for (const NamedMDNode &named : program.named_metadata()) {
    NamedMDNode *own = into.getOrInsertNamedMetadata(named.getName());
    for (unsigned at = 0, end = named.getNumOperands(); at != end; ++at)
      own->addOperand(mapper.mapMDNode(*named.getOperand(at)));
  }
}

} // namespace

Expected<std::vector<std::unique_ptr<Module>>> Partition::split(Module &optimized,
                                                                const Globals &globals) const {
  std::vector<std::unique_ptr<Module>> made;
  made.reserve(binList.size());
  for (unsigned bin = 0; bin < binList.size(); ++bin) {
    auto module = std::make_unique<Module>(binList[bin].name, optimized.getContext());
    share(optimized, *module);
    // Module-level assembly is defined once, in the first bin.
    if (bin == 0)
      module->setModuleInlineAsm(optimized.getModuleInlineAsm());
    // The bin's own symbols, in the program's order, moved into it, each
    // mapped to itself before anything is remapped.
    SmallVector<unsigned, 0> own(members[bin].begin(), members[bin].end());
    llvm::sort(own);
    ValueToValueMapTy map;
    for (unsigned symbol : own) {
      GlobalValue &value = globals.value(symbol);
      move(value, *module);
      map[&value] = &value;
    }
    // The constants the bin copies, in the order the mapper meets them.
    SmallVector<GlobalVariable *, 0> copies;
    auto make = [&](GlobalValue &global) -> Value * {
      const Home &home = homes[globals.placeOf(global)];
      assert((!std::holds_alternative<Defined>(home) || std::get<Defined>(home).bin != bin) &&
             "a bin's own symbol is mapped to itself before any is remapped");
      return idr::match(
          home,
          [&](Copied) -> Value * {
            return copies.emplace_back(copy(cast<GlobalVariable>(global), *module));
          },
          [&](const idr::OneOf<Declared, Defined> auto &) -> Value * {
            return declare(global, *module);
          });
    };
    Materializer materializer(make);
    ValueMapper mapper(map, mapped, nullptr, &materializer);
    for (unsigned symbol : own)
      remap(globals.value(symbol), mapper);
    // A copy's initializer is mapped once the bin's symbols are, and may
    // meet constants of its own to copy, which join the list.
    for (std::size_t next = 0; next < copies.size(); ++next)
      remap(*copies[next], mapper);
    mapNamed(optimized, *module, mapper);
    made.push_back(std::move(module));
  }
  // What is left of the program (declarations, and the constants each bin
  // holds its own copy of) names what the bins moved out; it lets go of
  // every reference, so a bin's module may be destroyed before it.
  optimized.dropAllReferences();
  // Each bin checked by LLVM's verifier once every bin is made: until a
  // bin is, its functions still lie in the program and name the made bins'
  // symbols, whose users the verifier reads. A bin that names a symbol it
  // neither holds nor declares, or holds one another module owns, is the
  // partition's error, never an object; every bin then lets go of its
  // references, so none is destroyed while a use of what it defined is
  // live, and the error is what reaches the caller.
  for (const std::unique_ptr<Module> &module : made) {
    std::string broken;
    raw_string_ostream why(broken);
    if (!verifyModule(*module, &why))
      continue;
    for (const std::unique_ptr<Module> &bin : made)
      bin->dropAllReferences();
    return createStringError("bin " + module->getModuleIdentifier() +
                             " is no module of its own: " + broken);
  }
  return made;
}
