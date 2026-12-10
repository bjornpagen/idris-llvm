# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
PRESET ?= dev
STACK_BYTES ?= 16777216
SIGNAL_BYTES ?= 262144
OUTSIDE_BYTES ?= 1048576

STACK_ARGS = \
	-DIDRIS_MLIR_TOOL_STACK_BYTES=$(STACK_BYTES) \
	-DIDRIS_MLIR_TOOL_SIGNAL_BYTES=$(SIGNAL_BYTES) \
	-DIDRIS_MLIR_OUTSIDE_STACK_BYTES=$(OUTSIDE_BYTES)

.PHONY: help doctor bootstrap configure build clean

help:
	@echo "idris-llvm (see BANKRUPTCY.md)"
	@echo "  make doctor      check host tools and pinned toolchain"
	@echo "  make bootstrap   build pinned MLIR-free toolchain into .toolchain/"
	@echo "  make build       configure and build C++ runtime + core (PRESET=$(PRESET))"
	@echo "  make clean       remove build/"

doctor:
	@sh tools/doctor.sh

bootstrap:
	@sh tools/bootstrap.sh

configure:
	@.toolchain/cmake/bin/cmake --preset $(PRESET) $(STACK_ARGS)

build: configure
	@.toolchain/cmake/bin/cmake --build --preset $(PRESET)

clean:
	@rm -rf build
