# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
PRESET ?= dev
STACK_BYTES ?= 16777216
SIGNAL_BYTES ?= 262144
OUTSIDE_BYTES ?= 1048576

STACK_ARGS = \
	-DIDRIS_LLVM_TOOL_STACK_BYTES=$(STACK_BYTES) \
	-DIDRIS_LLVM_TOOL_SIGNAL_BYTES=$(SIGNAL_BYTES) \
	-DIDRIS_LLVM_OUTSIDE_STACK_BYTES=$(OUTSIDE_BYTES)

STOCK := .toolchain/idris2
VERSION := $(shell awk '$$1=="version" {print $$3; exit}' $(STOCK)/src/libs/prelude/prelude.ipkg 2>/dev/null)
API := idris2-$(VERSION)
HOST := build/idris2-host/$(API)
LOCAL := build/idris2/$(API)
FRONT := compiler/front/build/exec/idris-llvm-front
EMIT := compiler/uop/build/exec/idris-llvm
RUNTIME_ENV = IDRIS_LLVM_ROOT="$(CURDIR)" IDRIS_LLVM_RUNTIME_DIR="$(CURDIR)/build/$(PRESET)/runtime"
IDRIS_HOST_ENV = \
	CHEZ="$(CURDIR)/.toolchain/chez/bin/scheme" \
	PATH="$(CURDIR)/.toolchain/chez/bin:$$PATH" \
	IDRIS2_PREFIX="$(CURDIR)/build/idris2-host" \
	IDRIS2_DATA="$(CURDIR)/$(STOCK)/$(API)/support" \
	IDRIS2_LIBS="$(CURDIR)/$(STOCK)/$(API)/lib" \
	IDRIS2_PACKAGE_PATH="$(CURDIR)/$(HOST):$(CURDIR)/$(STOCK)/$(API)"
IDRIS = $(IDRIS_HOST_ENV) "$(CURDIR)/$(STOCK)/bin/idris2" --quiet
INSTALL = $(FRONT) --prefix "$(CURDIR)/build/idris2" --install-pkg

.PHONY: help doctor bootstrap configure runtime emit build uop-check front verify-prefix test wasm-test self-deps self clean

help:
	@echo "idris-llvm (Idris 2 compiler + freestanding Rust runtime)"
	@echo "  make doctor      check host tools and pinned toolchain"
	@echo "  make bootstrap   build pinned MLIR-free toolchain into .toolchain/"
	@echo "  make runtime     build native and Wasm64 runtime archives (PRESET=$(PRESET))"
	@echo "  make metal-run   build the optional idris-ml-run Metal plan runner (macOS)"
	@echo "  make emit        build pure-Idris LLVM 24 backend driver (idris-llvm)"
	@echo "  make build       build the hosted seed, libraries and runtime (PRESET=$(PRESET))"
	@echo "  make uop-check   type-check, prove, and run the Idris UOp kernel oracle"
	@echo "  make front       build the frontend and its local libraries"
	@echo "  make self-deps   install the compiler packages for native self-hosting"
	@echo "  make test        run UOp proofs and the Idris --checked contract suite"
	@echo "  make wasm-test   exercise compiled Wasm64 libraries in Node"
	@echo "  make self        publish both native compilers after stage 2 == stage 3"
	@echo "  make clean       remove build artifacts"

doctor:
	@sh tools/doctor.sh

bootstrap:
	@sh tools/bootstrap.sh all

configure:
	@.toolchain/cmake/bin/cmake --preset $(PRESET) $(STACK_ARGS)

runtime: configure
	@.toolchain/cmake/bin/cmake --build --preset $(PRESET)

.PHONY: metal-run
metal-run: configure
	@.toolchain/cmake/bin/cmake --build --preset $(PRESET) --target idris-ml-run

# Each compiler writes its own TTC format. The installed manifest is the
# last file it writes, so a missing package is a missing prerequisite.
installed = $(shell awk '$$1=="package" {p=$$2} $$1=="version" {print p "-" $$3 "/" p ".ipkg"; exit}' $(1))
LINEAR := $(call installed,libs/idris-linear/idris-linear.ipkg)
ARRAY := $(call installed,libs/idris-array/idris-array.ipkg)
HASH := $(call installed,libs/idris-hash/idris-hash.ipkg)
JSON := $(call installed,libs/idris-json/idris-json.ipkg)
CHECKER := $(call installed,compiler/checker/idris-llvm-checker.ipkg)
PIPELINE := $(call installed,compiler/uop/idris-llvm-pipeline.ipkg)
FRONT_LIBS := $(LINEAR) $(ARRAY) $(HASH) $(JSON)
SELF_LIBS := $(CHECKER) $(PIPELINE)

# The package owns its entire version directory. Stage beside it so that
# removed modules disappear on publication and a failed install keeps the
# previous package. DESTDIR leaves dependency lookup at the live prefix.
define publish-package
set -e; dest="$(abspath $(@D))"; \
  mkdir -p "$${dest%/*}"; \
  stage=$$(mktemp -d "$${dest%/*}/.install.XXXXXXXX"); \
  trap 'if [ -d "$$stage/old" ] && [ ! -e "$$dest" ]; then mv "$$stage/old" "$$dest" || exit 1; fi; rm -rf "$$stage"' EXIT; \
  trap 'exit 1' HUP INT TERM; \
  DESTDIR="$$stage" $(1); \
  test -s "$$stage$$dest/$(@F)"; \
  if [ -d "$$dest" ]; then mv "$$dest" "$$stage/old"; fi; \
  mv "$$stage$$dest" "$$dest"
endef

# Our manifests end with the module list. Reading that list keeps missing
# files in the graph and separates packages that share a source directory.
inputs = $(1) Makefile $(shell awk -v dir="$(dir $(1))" '\
	/^sourcedir/ {gsub(/"/, "", $$3); dir = dir $$3 "/"} \
	/^modules/ {mods = 1; sub(/^modules/, "")} \
	mods {sub(/--.*/, ""); gsub(/[,=]/, " "); gsub(/\./, "/"); \
	      for (i=1; i<=NF; ++i) print dir $$i ".idr"}' $(1))

$(HOST)/$(LINEAR) $(LOCAL)/$(LINEAR): $(call inputs,libs/idris-linear/idris-linear.ipkg)
$(HOST)/$(ARRAY) $(LOCAL)/$(ARRAY): $(call inputs,libs/idris-array/idris-array.ipkg)
$(HOST)/$(JSON) $(LOCAL)/$(JSON): $(call inputs,libs/idris-json/idris-json.ipkg)
$(HOST)/$(CHECKER) $(LOCAL)/$(CHECKER): $(call inputs,compiler/checker/idris-llvm-checker.ipkg)
$(HOST)/$(PIPELINE) $(LOCAL)/$(PIPELINE): $(call inputs,compiler/uop/idris-llvm-pipeline.ipkg)

$(HOST)/$(LINEAR) $(HOST)/$(JSON): $(STOCK)/provenance.json
$(HOST)/$(ARRAY): $(HOST)/$(LINEAR)
$(HOST)/$(CHECKER) $(HOST)/$(PIPELINE): $(HOST)/$(ARRAY)
$(addprefix $(HOST)/,$(LINEAR) $(ARRAY) $(JSON) $(PIPELINE)):
	@echo "Installing $< for stock Idris"
	@$(call publish-package,$(IDRIS) --install "$<")

# Inlined parser code refers to private case helpers whose names can change
# without changing the interface hash. Build the checker as a unit on edits.
$(HOST)/$(CHECKER):
	@echo "Installing $< for stock Idris"
	@$(call publish-package,$(IDRIS) --build-dir "$$stage/checker" --install "$<")

$(EMIT): $(call inputs,compiler/uop/idris-llvm-emit.ipkg) $(HOST)/$(PIPELINE)
	@$(IDRIS) --build $<

$(FRONT): $(call inputs,compiler/front/idris-llvm-front.ipkg) $(HOST)/$(CHECKER) $(HOST)/$(PIPELINE)
	@$(IDRIS) --build $<

# Keep the frontend's build products out of the pinned sources.
PRELUDE := $(LOCAL)/prelude-$(VERSION)/prelude.ipkg
BASE := $(LOCAL)/base-$(VERSION)/base.ipkg
$(PRELUDE): $(FRONT) $(STOCK)/provenance.json
$(BASE): $(PRELUDE)
$(PRELUDE) $(BASE):
	@set -e; dir=$$(mktemp -d build/$(@F:.ipkg=).XXXXXXXX); \
	  trap 'rm -rf "$$dir"' EXIT; \
	  cp -R $(filter-out %/build,$(wildcard $(STOCK)/src/libs/$(@F:.ipkg=)/*)) "$$dir"; \
	  $(INSTALL) "$$dir/$(@F)"

$(LOCAL)/$(LINEAR) $(LOCAL)/$(JSON): $(BASE)
$(LOCAL)/$(ARRAY): $(LOCAL)/$(LINEAR)
$(LOCAL)/$(HASH): $(call inputs,libs/idris-hash/idris-hash.ipkg) $(LOCAL)/$(ARRAY)
$(LOCAL)/$(CHECKER) $(LOCAL)/$(PIPELINE): $(LOCAL)/$(ARRAY)
$(addprefix $(LOCAL)/,$(FRONT_LIBS) $(SELF_LIBS)):
	@$(call publish-package,$(INSTALL) "$<")

FRONT_PACKAGES := $(PRELUDE) $(BASE) $(addprefix $(LOCAL)/,$(FRONT_LIBS))

emit: $(EMIT)
front: $(FRONT) $(HOST)/$(JSON) $(FRONT_PACKAGES)
build: runtime emit front

# Inspect the same manifests without rebuilding a missing package.
verify-prefix:
	@for pkg in $(FRONT_PACKAGES); do \
	  test -s "$$pkg" || { echo "error: missing $$pkg, run make front" >&2; exit 1; }; \
	done

uop-check: $(HOST)/$(ARRAY)
	@$(IDRIS_HOST_ENV) sh -c 'cd compiler/uop && ../../.toolchain/idris2/bin/idris2 --build idris-llvm-uop.ipkg && ./build/exec/uop-check'

test: uop-check build front
	@$(RUNTIME_ENV) python3 tools/run_tests.py \
	  --suite tests \
	  --compiler compiler/uop/build/exec/idris-llvm \
	  --frontend compiler/front/build/exec/idris-llvm-front \
	  --prefix build/idris2 \
	  --checked

wasm-test: runtime front emit
	@$(RUNTIME_ENV) $(IDRIS_HOST_ENV) sh -ec '. tools/host.sh; "$${timeout_cmd:?$$timeout_missing}" 240 node tests/wasm-library/check.mjs'

self-deps: $(addprefix $(LOCAL)/,$(SELF_LIBS))

self: build self-deps
	@$(RUNTIME_ENV) sh tools/self.sh

clean:
	@rm -rf build compiler/uop/build compiler/uop/build-emit compiler/front/build compiler/checker/build \
	  libs/idris-linear/build libs/idris-array/build libs/idris-hash/build libs/idris-json/build
