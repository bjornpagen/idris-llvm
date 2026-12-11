# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Clean CMake build graph for the closed 45-op UOp IR core, LLVM 24 / Metal /
# PTX backends, idris-llvm driver, and contract test suite. Zero MLIR, zero
# TableGen, zero ODS.

if(DEFINED IDRIS_LLVM_TOOLCHAIN_ROOT AND EXISTS "${IDRIS_LLVM_TOOLCHAIN_ROOT}/llvm/lib/cmake/llvm")
	find_package(LLVM REQUIRED CONFIG
		PATHS "${IDRIS_LLVM_TOOLCHAIN_ROOT}/llvm/lib/cmake/llvm"
		NO_DEFAULT_PATH)
else()
	find_package(LLVM REQUIRED CONFIG)
endif()

set(IDRIS_LLVM_COMPONENTS
	core
	support
	irreader
	analysis
	codegen
	passes
	target
	targetparser
	transformutils
	mc
	asmparser
	AArch64
	X86
)

set(IDRIS_HAS_NVPTX_DEF 0)
if("NVPTX" IN_LIST LLVM_TARGETS_TO_BUILD)
	list(APPEND IDRIS_LLVM_COMPONENTS NVPTX)
	set(IDRIS_HAS_NVPTX_DEF 1)
endif()

llvm_map_components_to_libnames(IDRIS_LLVM_LIBS ${IDRIS_LLVM_COMPONENTS})

set(IDRIS_CORE_SOURCES
	Target/HwTarget.cpp
	UOp/BigInt.cpp
	UOp/Meta.cpp
	UOp/ExtSym.cpp
	UOp/Encode.cpp
	UOp/Decode.cpp
	UOp/Print.cpp
	UOp/Verify.cpp
	UOp/VerifyOps.cpp
	UOp/VerifyPerceus.cpp
	UOp/Builder.cpp
	Opt/PropsTypes.cpp
	Opt/PropsEffects.cpp
	Opt/ConstFold.cpp
	Opt/Zone.cpp
	Opt/Inline.cpp
	Opt/Dce.cpp
	Opt/RewriteAlu.cpp
	Opt/StrWriter.cpp
	Opt/Rewrite.cpp
	Opt/DefuncCollect.cpp
	Opt/DefuncLower.cpp
	Opt/ArraysFuse.cpp
	Opt/Rangeify.cpp
	Mem/Layout.cpp
	Mem/StaticPromote.cpp
	Mem/BorrowInfer.cpp
	Mem/PerceusLive.cpp
	Mem/Perceus.cpp
	Mem/Reuse.cpp
	Mem/TailPromote.cpp
	Mem/Trmc.cpp
	Mem/AccumLoop.cpp
	Mem/FrameCycles.cpp
	Mem/FrameTransform.cpp
	Emit/Metal/MetalTypes.cpp
	Emit/Metal/MetalExpr.cpp
	Emit/Metal/MetalKernel.cpp
	Emit/Metal/MetalMma.cpp
	Emit/Metal/RuntimeMetal.mm
	Emit/PTX/PtxTypes.cpp
	Emit/PTX/PtxAlu.cpp
	Emit/PTX/PtxControl.cpp
	Emit/PTX/PtxMma.cpp
	Emit/LLVM/Constants.cpp
	Emit/LLVM/RcFast.cpp
	Emit/LLVM/Drop.cpp
	Emit/LLVM/DropScc.cpp
	Emit/LLVM/ScalarOps.cpp
	Emit/LLVM/Control.cpp
	Emit/LLVM/CellOps.cpp
	Emit/LLVM/Loops.cpp
	Emit/LLVM/MemoStr.cpp
	Emit/LLVM/Pipeline.cpp
)

if(APPLE)
	# Ensure Objective-C++ uses the exact same pinned Clang + libc++ as C++.
	set(CMAKE_OBJCXX_COMPILER "${CMAKE_CXX_COMPILER}")
	if(DEFINED CMAKE_CXX_COMPILER_TARGET)
		set(CMAKE_OBJCXX_COMPILER_TARGET "${CMAKE_CXX_COMPILER_TARGET}")
	endif()
	set(CMAKE_OBJCXX_STANDARD 26)
	set(CMAKE_OBJCXX_STANDARD_REQUIRED ON)
	set(CMAKE_OBJCXX_EXTENSIONS OFF)
	enable_language(OBJCXX)
	set_source_files_properties(Emit/Metal/RuntimeMetal.mm PROPERTIES
		COMPILE_OPTIONS "-fobjc-arc;-fno-exceptions;-fno-rtti;-D_LIBCPP_HARDENING_MODE=_LIBCPP_HARDENING_MODE_EXTENSIVE"
	)
else()
	set_source_files_properties(Emit/Metal/RuntimeMetal.mm PROPERTIES LANGUAGE CXX)
endif()

add_library(idris_core STATIC ${IDRIS_CORE_SOURCES})

target_include_directories(idris_core PUBLIC "${CMAKE_CURRENT_SOURCE_DIR}")
target_include_directories(idris_core SYSTEM PRIVATE ${LLVM_INCLUDE_DIRS})

target_compile_definitions(idris_core PRIVATE
	__STDC_CONSTANT_MACROS
	__STDC_FORMAT_MACROS
	__STDC_LIMIT_MACROS
)
if(IDRIS_HAS_NVPTX_DEF)
	target_compile_definitions(idris_core PRIVATE IDRIS_LLVM_HAS_NVPTX=1)
endif()

target_link_libraries(idris_core
	PUBLIC
		${IDRIS_LLVM_LIBS}
	PRIVATE
		idris_llvm_language_profile
)

if(APPLE)
	target_link_libraries(idris_core PUBLIC "-framework Metal" "-framework Foundation")
endif()

# Default paths for linking compiled programs against the runtime archives.
set(IDRIS_DEFAULT_RT_PATH "")
set(IDRIS_DEFAULT_RT_CHECKED_PATH "")
if(TARGET idris_rt)
	set(IDRIS_DEFAULT_RT_PATH "$<TARGET_FILE:idris_rt>")
endif()
if(TARGET idris_rt_checked)
	set(IDRIS_DEFAULT_RT_CHECKED_PATH "$<TARGET_FILE:idris_rt_checked>")
endif()

set(IDRIS_DEFAULT_LINK_DEFS
	"IDRIS_LLVM_DEFAULT_CLANG=\"${CMAKE_C_COMPILER}\""
	"IDRIS_LLVM_DEFAULT_RT=\"${IDRIS_DEFAULT_RT_PATH}\""
	"IDRIS_LLVM_DEFAULT_RT_CHECKED=\"${IDRIS_DEFAULT_RT_CHECKED_PATH}\""
	"IDRIS_LLVM_DEFAULT_GMP=\"${IDRIS_LLVM_GMP}\""
)

add_executable(idris-llvm
	Driver/Cli.cpp
	Driver/Demos.cpp
	Driver/MetalDemo.cpp
	Driver/Main.cpp
)
target_compile_definitions(idris-llvm PRIVATE ${IDRIS_DEFAULT_LINK_DEFS})
target_link_libraries(idris-llvm PRIVATE idris_core idris_llvm_language_profile)
if(TARGET idris_rt AND TARGET idris_rt_checked)
	add_dependencies(idris-llvm idris_rt idris_rt_checked)
endif()

add_executable(uop_core_test
	tests/TestHarness.cpp
	tests/TestCore.cpp
	tests/TestGpu.cpp
	tests/TestNative.cpp
)
target_compile_definitions(uop_core_test PRIVATE ${IDRIS_DEFAULT_LINK_DEFS})
target_link_libraries(uop_core_test PRIVATE idris_core idris_llvm_language_profile)
if(TARGET idris_rt AND TARGET idris_rt_checked)
	add_dependencies(uop_core_test idris_rt idris_rt_checked)
endif()
