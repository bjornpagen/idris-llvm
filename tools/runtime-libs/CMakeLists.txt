# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
cmake_minimum_required(VERSION 4.0)
project(idris_deps LANGUAGES C CXX)
include(Target.cmake)
set(CMAKE_CXX_STANDARD 26)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_CXX_SCAN_FOR_MODULES OFF)
set(ryu "${CMAKE_CURRENT_SOURCE_DIR}/../../third_party/ryu")

# Only the C interfaces leave this build. Every library is compiled for the
# same baseline, with assertions enabled and no C++ runtime or unwinder.
set(SNMALLOC_HEADER_ONLY_LIBRARY ON CACHE BOOL "" FORCE)
set(SNMALLOC_BUILD_TESTING OFF CACHE BOOL "" FORCE)
set(SNMALLOC_MIN_ALLOC_STEP_SIZE 8 CACHE STRING "" FORCE)
set(SNMALLOC_PAGESIZE ${IDRIS_LLVM_PAGE_SIZE} CACHE STRING "" FORCE)
set(SNMALLOC_USE_SELF_VENDORED_STL ON CACHE BOOL "" FORCE)
set(CMAKE_DISABLE_FIND_PACKAGE_Backtrace TRUE)
add_subdirectory("${IDRIS_LLVM_SNMALLOC}" snmalloc EXCLUDE_FROM_ALL SYSTEM)

add_library(idris_deps STATIC Snmalloc.cc Simd.cc "${IDRIS_LLVM_SIMDUTF}/src/simdutf.cpp" "${ryu}/ryu/d2s.c")
target_link_libraries(idris_deps PRIVATE snmalloc)
target_include_directories(idris_deps SYSTEM PRIVATE
	"${IDRIS_LLVM_SIMDUTF}/include" "${IDRIS_LLVM_SIMDUTF}/src" "${ryu}")
target_compile_options(idris_deps PRIVATE
	-O3 -UNDEBUG -fno-strict-aliasing -ffp-contract=off
	${IDRIS_LLVM_BASELINE_CPU} ${IDRIS_LLVM_RUNTIME_BITCODE_FLAGS}
	${IDRIS_LLVM_RUNTIME_SECTIONS} ${IDRIS_LLVM_STACK_PROBES}
	"$<$<COMPILE_LANGUAGE:CXX>:-fno-exceptions;-fno-rtti;-fno-threadsafe-statics>")
set_source_files_properties(Snmalloc.cc Simd.cc PROPERTIES COMPILE_OPTIONS
	"-Wall;-Wextra;-Wpedantic;-Werror;-Wconversion;-Wsign-conversion;-Wshadow;-Wcast-align;-Wnull-dereference;-Wformat=2")
target_compile_definitions(idris_deps PRIVATE
	IDRIS_RT_PAGE_SIZE=${IDRIS_LLVM_PAGE_SIZE}
	SNMALLOC_CHECK_CLIENT_MITIGATIONS=pal_enforce_access
	"IDRIS_RT_SIMDUTF_HEADER=\"simdutf/${IDRIS_LLVM_RUNTIME_SIMDUTF}/implementation.h\""
	IDRIS_RT_SIMDUTF_CLASS=simdutf::${IDRIS_LLVM_RUNTIME_SIMDUTF}::implementation
	SIMDUTF_NO_LIBCXX=1 SIMDUTF_FEATURE_UTF16=0 SIMDUTF_FEATURE_UTF32=0
	SIMDUTF_FEATURE_ASCII=0 SIMDUTF_FEATURE_LATIN1=0 SIMDUTF_FEATURE_BASE64=0
	SIMDUTF_FEATURE_DETECT_ENCODING=0)
foreach(implementation icelake haswell westmere arm64 ppc64 rvv lsx lasx fallback)
	string(TOUPPER "${implementation}" upper)
	target_compile_definitions(idris_deps PRIVATE
		"SIMDUTF_IMPLEMENTATION_${upper}=$<STREQUAL:${implementation},${IDRIS_LLVM_RUNTIME_SIMDUTF}>")
endforeach()
install(TARGETS idris_deps ARCHIVE DESTINATION lib)
