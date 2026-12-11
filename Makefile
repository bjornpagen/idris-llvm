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

.PHONY: help doctor bootstrap configure build uop-check front test clean

help:
	@echo "idris-llvm"
	@echo "  make doctor      check host tools and pinned toolchain"
	@echo "  make bootstrap   build pinned MLIR-free toolchain into .toolchain/"
	@echo "  make build       configure and build C++ runtime + core (PRESET=$(PRESET))"
	@echo "  make uop-check   type-check, prove, and run the 45-op Idris UOp kernel oracle"
	@echo "  make front       build the Idris 2 -> UIRM frontend executable"
	@echo "  make test        run UOp proofs, C++ core/GPU/backend tests, and Idris contract suite"
	@echo "  make clean       remove build/"

doctor:
	@sh tools/doctor.sh

bootstrap:
	@sh tools/bootstrap.sh

configure:
	@.toolchain/cmake/bin/cmake --preset $(PRESET) $(STACK_ARGS)

build: configure
	@.toolchain/cmake/bin/cmake --build --preset $(PRESET)

uop-check:
	@CHEZ="$(CURDIR)/.toolchain/chez/bin/scheme" PATH="$(CURDIR)/.toolchain/chez/bin:$$PATH" \
	  sh -c 'cd compiler/uop && ../../.toolchain/idris2/bin/idris2 --build idris-llvm-uop.ipkg && ./build/exec/uop-check'

front:
	@CHEZ="$(CURDIR)/.toolchain/chez/bin/scheme" \
	  PATH="$(CURDIR)/.toolchain/chez/bin:$$PATH" \
	  IDRIS2_PREFIX="$(CURDIR)/build/idris2-host" \
	  IDRIS2_DATA="$(CURDIR)/.toolchain/idris2/idris2-0.8.0/support" \
	  IDRIS2_LIBS="$(CURDIR)/.toolchain/idris2/idris2-0.8.0/lib" \
	  IDRIS2_PACKAGE_PATH="$(CURDIR)/build/idris2-host/idris2-0.8.0:$(CURDIR)/.toolchain/idris2/idris2-0.8.0" \
	  sh -c 'cd compiler/front && ../../.toolchain/idris2/bin/idris2 --build idris-llvm-front.ipkg'

test: uop-check build front
	@python3 tools/run_tests.py \
	  --uop-tests build/$(PRESET)/core/uop_core_test \
	  --compiler build/$(PRESET)/core/idris-llvm \
	  --frontend compiler/front/build/exec/idris-llvm-front \
	  --checked

clean:
	@rm -rf build compiler/uop/build compiler/front/build
