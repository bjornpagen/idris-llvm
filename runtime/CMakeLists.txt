# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen

# The compiler and generated programs draw members from one archive. Only
# generated programs pull in the start entry. The shard pool and reactor
# are independent archive members. The bootstrap builds all C++ dependencies.
set(deps "${toolchain_toolchain}/runtime-libs/lib/libidris_deps.a")
if(NOT EXISTS "${deps}")
	message(FATAL_ERROR "Missing ${deps}. Run tools/bootstrap.sh deps")
endif()

set(rust_out "${CMAKE_CURRENT_BINARY_DIR}/rust")
set(rust_build "${PROJECT_SOURCE_DIR}/tools/runtime-rust.sh")
set(members idris_rt idris_rt_entry idris_rt_checked idris_rt_checked_entry idris_rt_shard idris_rt_reactor_native)
list(TRANSFORM members PREPEND "${rust_out}/" OUTPUT_VARIABLE bitcode)
list(TRANSFORM bitcode APPEND ".bc")
add_custom_command(
	OUTPUT ${bitcode} "${CMAKE_CURRENT_BINARY_DIR}/idris-llvm-jobs"
		"${CMAKE_CURRENT_BINARY_DIR}/wasm64-unknown-unknown/libidris_rt.a"
	COMMAND "${CMAKE_COMMAND}" -E env ${IDRIS_LLVM_RUST_ENV}
		"IDRIS_RT_PAGE_SIZE=${IDRIS_LLVM_PAGE_SIZE}"
		"IDRIS_RT_OUTSIDE_STACK_BYTES=${IDRIS_LLVM_OUTSIDE_STACK_BYTES}"
		"IDRIS_RT_PROGRAM_CPU_FEATURES=${IDRIS_LLVM_PROGRAM_CPU_FEATURES}"
		sh "${rust_build}" "${rust_out}" "${CMAKE_AR}" "${CMAKE_C_COMPILER}"
		"-Ctarget-cpu=${IDRIS_LLVM_BASELINE_CPU_NAME}" ${IDRIS_LLVM_RUST_FLAGS}
	DEPENDS "${rust_build}" "${PROJECT_SOURCE_DIR}/tools/toolchain.sh"
		"${PROJECT_SOURCE_DIR}/packages/rust2idris/rust-toolchain.toml"
		"${PROJECT_SOURCE_DIR}/packages/rust2idris/rustc-commit"
		rust/Cargo.lock rust/Cargo.toml rust/lib.rs rust/frames.rs rust/strings.rs
		rust/entry/Cargo.toml rust/entry/lib.rs rust/entry/layout.rs
		rust/strings/build.rs rust/strings/decimal.rs rust/start.rs rust/end.rs
		rust/memory.rs rust/memory/arrays.rs rust/memory/counting.rs rust/memory/heap.rs
		rust/memory/native.rs rust/memory/buffer.rs rust/numeric/numeral.rs
		rust/word.rs rust/numeric.rs rust/numeric/arithmetic.rs rust/numeric/bitwise.rs
		rust/numeric/gmp.rs rust/numeric/text.rs
		rust/platform.rs rust/platform/cgroups.rs rust/platform/files.rs
		rust/platform/process.rs rust/platform/stacks.rs
		rust/io.rs rust/io/files.rs rust/io/handles.rs rust/io/output.rs rust/io/streams.rs
		rust/wasm/mod.rs rust/wasm/codec.rs rust/wasm/integer.rs
		rust/shard/Cargo.toml rust/shard/lib.rs rust/shard/scope.rs rust/shard/rows.rs
		rust/reactor/abi.rs rust/reactor/native/Cargo.toml rust/reactor/native/lib.rs
		rust/reactor/native/readiness.rs rust/reactor/native/platform.rs
		rust/reactor/native/platform/kqueue.rs rust/reactor/native/platform/epoll.rs
		Platform/Posix/Monotonic.rs rust/jobs/Cargo.toml rust/jobs/main.rs rust/jobs/hash.rs
	VERBATIM)

set(native_flags -O3 ${IDRIS_LLVM_BASELINE_CPU} ${IDRIS_LLVM_RUNTIME_BITCODE_FLAGS}
	${IDRIS_LLVM_RUNTIME_SECTIONS} ${IDRIS_LLVM_STACK_PROBES} -fno-strict-aliasing -ffp-contract=off)
# Only the program's primitive definitions participate in cross-module
# imports. Entry, shard and reactor objects remain demand-loaded archive members.
set(thin_core "${CMAKE_CURRENT_BINARY_DIR}/idris_rt.thin.o")
add_custom_command(OUTPUT "${thin_core}"
	COMMAND "${IDRIS_LLVM_CLANG_BIN}/opt" -passes=verify --thinlto-bc
		"${rust_out}/idris_rt.bc" -o "${thin_core}"
	DEPENDS "${rust_out}/idris_rt.bc" "${IDRIS_LLVM_CLANG_BIN}/opt"
	VERBATIM)
foreach(member IN LISTS members)
	if(member STREQUAL "idris_rt")
		set(ir "${thin_core}")
	else()
		set(ir "${rust_out}/${member}.bc")
	endif()
	set(measure "")
	set(usage "")
	if(member STREQUAL "idris_rt_reactor_native" AND CMAKE_SYSTEM_NAME STREQUAL "Linux")
		set(measure -fstack-usage)
		set(usage "${rust_out}/${member}.su")
	endif()
	add_custom_command(
		OUTPUT "${rust_out}/${member}.o"
		BYPRODUCTS ${usage}
		COMMAND "${CMAKE_C_COMPILER}" "--target=${CMAKE_C_COMPILER_TARGET}" ${native_flags} ${measure}
			-Wno-override-module -x ir -c "${ir}" -o "${rust_out}/${member}.o"
		DEPENDS "${ir}"
		VERBATIM)
endforeach()

# Measure the shared native member once. Only owner imports add these
# reservations to their generated program's stack plan.
set(reactor "${rust_out}/idris_rt_reactor_native.o")
set(reactor_stack "${CMAKE_CURRENT_BINARY_DIR}/reactor-stack")
add_custom_command(OUTPUT "${reactor_stack}"
	COMMAND sh "${CMAKE_CURRENT_SOURCE_DIR}/rust/reactor/stack.sh"
		"${IDRIS_LLVM_CLANG_BIN}" "${reactor}" "${reactor_stack}" "${CMAKE_SYSTEM_NAME}"
		"${CMAKE_SIZEOF_VOID_P}"
	DEPENDS "${reactor}" rust/reactor/stack.sh
	VERBATIM)
add_custom_target(idris_rt_reactor_stack DEPENDS "${reactor_stack}")

# llvm-ar's L modifier incorporates the individual members of the pinned
# archive. A changed dependency must also invalidate the static link step.
set_source_files_properties(rust/platform/cpu.c PROPERTIES OBJECT_DEPENDS "${deps}")
function(runtime_archive name checked)
	add_library(${name} STATIC "${rust_out}/${name}.o" "${rust_out}/${name}_entry.o"
		"${rust_out}/idris_rt_shard.o" "${reactor}" rust/platform/cpu.c)
	add_dependencies(${name} idris_rt_reactor_stack)
	target_include_directories(${name} PUBLIC "${CMAKE_CURRENT_SOURCE_DIR}" "${CMAKE_CURRENT_SOURCE_DIR}/Tables")
	set(defs "IDRIS_RT_CPU_FEATURES_FILE=\"${IDRIS_LLVM_RUNTIME_CPU_FEATURES}\""
		IDRIS_RT_CHECKED=${checked} IDRIS_RT_PAGE_SIZE=${IDRIS_LLVM_PAGE_SIZE}
		IDRIS_RT_OUTSIDE_STACK_BYTES=${IDRIS_LLVM_OUTSIDE_STACK_BYTES}
		"IDRIS_RT_PROGRAM_CPU_FEATURES=\"${IDRIS_LLVM_PROGRAM_CPU_FEATURES}\"")
	target_compile_definitions(${name} PUBLIC ${defs})
	target_compile_options(${name} PRIVATE -UNDEBUG ${native_flags})
	target_link_libraries(${name} PRIVATE idris_llvm_warnings)
	if(CMAKE_SYSTEM_NAME STREQUAL "Linux")
		target_link_libraries(${name} INTERFACE pthread)
	endif()
	set_target_properties(${name} PROPERTIES INTERFACE_IDRIS_RT ${name}
		COMPATIBLE_INTERFACE_STRING IDRIS_RT ARCHIVE_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}")
	add_custom_command(TARGET ${name} POST_BUILD
		COMMAND "${CMAKE_AR}" qLsD "$<TARGET_FILE:${name}>" "${deps}" VERBATIM)

	list(TRANSFORM defs PREPEND "-D")
	list(JOIN defs "\n" flags)
	file(GENERATE OUTPUT "$<TARGET_FILE:${name}>.c-flags"
		CONTENT "-I${CMAKE_CURRENT_SOURCE_DIR}\n-I${CMAKE_CURRENT_SOURCE_DIR}/Tables\n${flags}\n")
endfunction()

runtime_archive(idris_rt 0)
runtime_archive(idris_rt_checked 1)
set(IDRIS_LLVM_RUNTIME_ARCHIVE "${CMAKE_CURRENT_BINARY_DIR}/libidris_rt.a" PARENT_SCOPE)
set(IDRIS_LLVM_CHECKED_RUNTIME_ARCHIVE "${CMAKE_CURRENT_BINARY_DIR}/libidris_rt_checked.a" PARENT_SCOPE)
set(IDRIS_LLVM_RUNTIME_FACTS "${CMAKE_CURRENT_BINARY_DIR}" PARENT_SCOPE)

file(CONFIGURE OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/page-size" CONTENT "${IDRIS_LLVM_PAGE_SIZE}\n")
file(CONFIGURE OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/symbol-prefix" CONTENT "${IDRIS_LLVM_SYMBOL_PREFIX}\n")
list(JOIN IDRIS_LLVM_BASELINE_CPU "\n" baseline)
file(CONFIGURE OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/baseline-cpu-flags" CONTENT "${baseline}\n")
string(REPLACE "," "\n" features "${IDRIS_LLVM_BASELINE_CPU_FEATURES}")
file(CONFIGURE OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/baseline-cpu-features" CONTENT "${features}\n")
set(calls memcpy memset memmove ${IDRIS_LLVM_CODEGEN_LIBRARY_CALLS})
list(JOIN calls "\n" names)
file(CONFIGURE OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/codegen-symbols" CONTENT "${names}\n")

# Link every member against libc, compiler-rt and GMP. Then check sections
# and weak references that the linker would accept.
add_executable(idris_rt_link_check link_check.c)
target_link_libraries(idris_rt_link_check PRIVATE "$<LINK_LIBRARY:WHOLE_ARCHIVE,idris_rt>" ${IDRIS_LLVM_GMP})
target_link_options(idris_rt_link_check PRIVATE ${IDRIS_LLVM_EXECUTABLE_FLAGS} ${IDRIS_LLVM_NO_UNWINDER})

list(JOIN IDRIS_LLVM_THREAD_LOCAL_SECTIONS "\n" tls)
file(CONFIGURE OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/thread-local-sections" CONTENT "${tls}\n")
set(check "${CMAKE_CURRENT_BINARY_DIR}/check-archive")
list(JOIN IDRIS_LLVM_CONSTRUCTOR_SECTIONS " " constructors)
list(JOIN IDRIS_LLVM_THREAD_LOCAL_SECTIONS " " thread_locals)
file(CONFIGURE OUTPUT "${check}" CONTENT [=[#!/bin/sh
exec sh '@CMAKE_CURRENT_SOURCE_DIR@/check-archive.sh' '@CMAKE_NM@' '@CMAKE_OBJDUMP@' \
  '@IDRIS_LLVM_SYMBOL_PREFIX@' '@constructors@' '@thread_locals@' "$@"
]=] @ONLY)
set(stamp "${CMAKE_CURRENT_BINARY_DIR}/idris_rt-archive.verified")
add_custom_command(OUTPUT "${stamp}"
	COMMAND sh "${check}" "$<TARGET_FILE:idris_rt>" "${stamp}"
	DEPENDS idris_rt idris_rt_link_check "${CMAKE_CURRENT_SOURCE_DIR}/check-archive.sh" "${check}"
	COMMENT "Checking the runtime archive"
	VERBATIM)
add_custom_target(idris_rt_check ALL DEPENDS "${stamp}")
