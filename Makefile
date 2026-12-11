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

IDRIS_HOST_ENV = \
	CHEZ="$(CURDIR)/.toolchain/chez/bin/scheme" \
	PATH="$(CURDIR)/.toolchain/chez/bin:$$PATH" \
	IDRIS2_PREFIX="$(CURDIR)/build/idris2-host" \
	IDRIS2_DATA="$(CURDIR)/.toolchain/idris2/idris2-0.8.0/support" \
	IDRIS2_LIBS="$(CURDIR)/.toolchain/idris2/idris2-0.8.0/lib" \
	IDRIS2_PACKAGE_PATH="$(CURDIR)/build/idris2-host/idris2-0.8.0:$(CURDIR)/.toolchain/idris2/idris2-0.8.0"

.PHONY: help doctor bootstrap configure runtime emit build uop-check front test self clean

help:
	@echo "idris-llvm (100% pure Idris 2 compiler + freestanding C++ runtime)"
	@echo "  make doctor      check host tools and pinned toolchain"
	@echo "  make bootstrap   build pinned MLIR-free toolchain into .toolchain/"
	@echo "  make runtime     build freestanding C++ runtime archives (PRESET=$(PRESET))"
	@echo "  make emit        build pure-Idris LLVM 24 backend driver (idris-llvm)"
	@echo "  make build       build runtime + pure-Idris LLVM 24 backend (PRESET=$(PRESET))"
	@echo "  make uop-check   type-check, prove, and run the 45-op Idris UOp kernel oracle"
	@echo "  make front       build the Idris 2 -> UIRM frontend executable"
	@echo "  make test        run UOp proofs and the 704-test Idris --checked contract suite"
	@echo "  make self        run native self-hosting (stage 1 -> stage 2 == stage 3)"
	@echo "  make clean       remove build artifacts"

doctor:
	@sh tools/doctor.sh

bootstrap:
	@sh tools/bootstrap.sh

configure:
	@.toolchain/cmake/bin/cmake --preset $(PRESET) $(STACK_ARGS)

runtime: configure
	@.toolchain/cmake/bin/cmake --build --preset $(PRESET)

emit:
	@$(IDRIS_HOST_ENV) sh -c 'cd compiler/uop && ../../.toolchain/idris2/bin/idris2 --build idris-llvm-emit.ipkg'

build: runtime emit

uop-check:
	@$(IDRIS_HOST_ENV) sh -c 'cd compiler/uop && ../../.toolchain/idris2/bin/idris2 --build idris-llvm-uop.ipkg && ./build/exec/uop-check'

front:
	@$(IDRIS_HOST_ENV) sh -c 'cd compiler/front && ../../.toolchain/idris2/bin/idris2 --build idris-llvm-front.ipkg'

test: uop-check build front
	@python3 tools/run_tests.py \
	  --suite tests \
	  --compiler compiler/uop/build/exec/idris-llvm \
	  --frontend compiler/front/build/exec/idris-llvm-front \
	  --prefix build/idris2 \
	  --checked

self: build front
	@sh tools/self.sh 3

clean:
	@rm -rf build compiler/uop/build compiler/uop/build-emit compiler/front/build
