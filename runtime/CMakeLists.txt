# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# The runtime:
# C++ with no exceptions, no RTTI and no C++ library at link time, built into
# static archives (`libidris_rt.a`, `libidris_rt_checked.a`, and optional
# `libidris_rt_tpu.a`) linked directly by pure-Idris `idris-llvm`.
# Every program links the runtime with no C++ library, so it has its own
# profile, not the tools'.

set(IDRIS_LLVM_THIRD_PARTY "${PROJECT_SOURCE_DIR}/third_party")
foreach(file
		fast_float/include/fast_float/fast_float.h
		ryu/ryu/d2s.c)
	if(NOT EXISTS "${IDRIS_LLVM_THIRD_PARTY}/${file}")
		message(FATAL_ERROR "third_party/${file} is missing; run: git submodule update --init")
	endif()
endforeach()
# snmalloc and simdutf are the copies the bootstrap exports from
# third_party with their patches applied (IDRIS_LLVM_SNMALLOC and
# IDRIS_LLVM_SIMDUTF, the toolchain file's): the runtime compiles the
# patched sources, never the checkouts.
if(NOT EXISTS "${IDRIS_LLVM_SNMALLOC}/src/snmalloc/snmalloc.h")
	message(FATAL_ERROR "the runtime's snmalloc is missing at ${IDRIS_LLVM_SNMALLOC}; run: tools/bootstrap.sh snmalloc")
endif()
if(NOT EXISTS "${IDRIS_LLVM_SIMDUTF}/src/simdutf.cpp")
	message(FATAL_ERROR "the runtime's simdutf is missing at ${IDRIS_LLVM_SIMDUTF}; run: tools/bootstrap.sh simdutf")
endif()

# snmalloc as its own build describes it, header-only: its interface target
# carries what it finds of the system, and what is ours: the step of its
# size classes (a cell of a header and two fields, 24 bytes, is a size
# class of its own), the target entry's page, and its own small STL, since
# the runtime links no C++ library. How it finds a thread's allocator and
# ends a thread, which a header-only build leaves to its user, is
# Alloc/Cells.cc's, by the archive's threads; its one mitigation is
# idris_rt_allocator's, which alone compiles it.
set(SNMALLOC_HEADER_ONLY_LIBRARY ON CACHE BOOL "" FORCE)
set(SNMALLOC_BUILD_TESTING OFF CACHE BOOL "" FORCE)
set(SNMALLOC_MIN_ALLOC_STEP_SIZE 8 CACHE STRING "" FORCE)
set(SNMALLOC_PAGESIZE ${IDRIS_LLVM_PAGE_SIZE} CACHE STRING "" FORCE)
set(SNMALLOC_USE_SELF_VENDORED_STL ON CACHE BOOL "" FORCE)
# A program links the system's C library and nothing else, in every build:
# snmalloc's build links the backtrace library in a debug build when it
# finds it, so it finds none.
set(CMAKE_DISABLE_FIND_PACKAGE_Backtrace TRUE)
add_subdirectory("${IDRIS_LLVM_SNMALLOC}" "${CMAKE_CURRENT_BINARY_DIR}/snmalloc"
	EXCLUDE_FROM_ALL SYSTEM)

# The runtime's units, one directory per part, each with one header its
# units share: its memory (Alloc), counting (Rc), strings (Strings), `cast`
# from String (Numerals), bigs (Big), doubles (Doubles), input and output,
# the standard streams and base's files, each a descriptor read and
# written through a buffer of the runtime's, and its directories, process,
# terminal, errors and clocks behind the handle table (Io), the program's
# entry and the runner (Start), and the one way a process ends (End). The
# memory's allocator, Alloc/Cells.cc, is no unit of the list: each archive
# compiles it as an object of its own (idris_rt_allocator). The platform
# layer (Platform) is implemented on every POSIX system by Platform/Posix,
# for what the host decides by the target entry's operating system unit
# (IDRIS_LLVM_RUNTIME_OS), and on the target's processor by the target
# entry's unit (IDRIS_LLVM_RUNTIME_CPU_TEST).
set(IDRIS_RT_SOURCES
	Alloc/Arenas.cc
	Alloc/Arrays.cc
	Alloc/Frames.cc
	Alloc/Gmp.cc
	Alloc/Peaks.cc
	Rc/Counting.cc
	Strings/Concat.cc
	Strings/Making.cc
	Strings/Order.cc
	Strings/Replacement.cc
	Strings/Scalars.cc
	Strings/Show.cc
	Strings/Simd.cc
	Numerals/Machine.cc
	Numerals/Reading.cc
	Big/Arithmetic.cc
	Big/Bitwise.cc
	Big/Compare.cc
	Big/Conversions.cc
	Big/Digits.cc
	Big/Operands.cc
	Big/Words.cc
	Doubles/Parsing.cc
	Doubles/Printing.cc
	Doubles/Truncation.cc
	Io/Buffer.cc
	Io/Bytes.cc
	Io/Channels.cc
	Io/Clock.cc
	Io/Directories.cc
	Io/Errors.cc
	Io/Files.cc
	Io/FileTimes.cc
	Io/Gathered.cc
	Io/Handles.cc
	Io/Lines.cc
	Io/Output.cc
	Io/Process.cc
	Io/Processors.cc
	Io/Terminal.cc
	Start/Arguments.cc
	Start/Entry.cc
	Start/Runner.cc
	End/End.cc
	Platform/Posix/Cgroups.cc
	Platform/Posix/Clocks.cc
	Platform/Posix/Directories.cc
	Platform/Posix/Faults.cc
	Platform/Posix/Files.cc
	Platform/Posix/Memory.cc
	Platform/Posix/Process.cc
	Platform/Posix/Processors.cc
	Platform/Posix/Stacks.cc
	Platform/Posix/Terminal.cc
	${IDRIS_LLVM_RUNTIME_OS}
	${IDRIS_LLVM_RUNTIME_CPU_TEST}
)

# What a unit that includes the runtime's headers reads: this directory
# (idris_rt.h, the C ABI; cpu_features.h; each part's header, by its path
# from here); the declarations generated from the dialect's specification
# (Tables/idris_rt_ops.h: the functions lowered code calls;
# Tables/idris_rt_records.h: the records it lays out), committed
# beside the sources; the runtime's numeric meanings shared with the compiler
# (Numeric/), each freestanding; and the target entry's list of the
# processor features programs may be compiled to use, which cpu_features.h
# includes and idris-llvm reads too. TARGET, a runtime archive,
# carries them with SCOPE: idris_rt to the link check, and the tools'
# runtime, idris_rt_threads, to every library that links it.
set(IDRIS_RT_INCLUDE_DIRECTORIES "${CMAKE_CURRENT_SOURCE_DIR}"
	"${CMAKE_CURRENT_SOURCE_DIR}/Tables")
set(IDRIS_RT_HEADER_DEFINITIONS
	"IDRIS_RT_CPU_FEATURES_FILE=\"${IDRIS_LLVM_RUNTIME_CPU_FEATURES}\"")
function(idris_rt_headers target scope)
	target_include_directories(${target} ${scope} ${IDRIS_RT_INCLUDE_DIRECTORIES})
	target_compile_definitions(${target} ${scope} ${IDRIS_RT_HEADER_DEFINITIONS})
endfunction()

# The runtime's profile, in every configuration:
# - optimized, since optnone bitcode would stay unoptimized in programs;
# - the target's baseline CPU (its entry in CMakeLists.txt), which the
#   native code idris-llvm links has; in a program every runtime function
#   but the baseline's takes the program's CPU;
# - bitcode with the native code, as the target's entry carries it: bitcode
#   for programs, native code for idris-llvm;
# - each function and datum in its own section, so the linker drops the
#   unused ones (the target entry's IDRIS_LLVM_RUNTIME_SECTIONS, which is
#   empty where the object's bitcode forbids them);
# - stack-clash protection in the native code idris-llvm and the prepared
#   runtime link, as in GMP and the tools, on every target: code the
#   compiler does not size touches every page it takes. A program's own
#   frames, the runtime bodies it joins among them, are sized by code
#   generation and checked against the guard when it is built, so the
#   bodies shed their probes when joined (linkRuntime)
#   (IDRIS_LLVM_STACK_PROBES, CMakeLists.txt);
# - no FP contraction;
# - no type-based aliasing, so no access of the runtime carries a type tag.
#   LLVM reads two accesses whose tags it tells apart as never touching the
#   same bytes, over the memory's whole life, and clang's tags of the
#   runtime's records would be a second copy of the cells' layout, the
#   specification's the one: a block comes back at its size class, a reuse
#   token takes a new shape and an arena's spare chunk is cut anew with no
#   access between the old shape and the new, where a string's byte count
#   and a big's limb count, at one offset under two records' tags, would be
#   told never to share a word, and a free block's link and the cell's
#   header that replaces it the same. The only type tags in a program are
#   the ones the lowering makes from the specification's layout
#   (tests/runtime-effects holds the prepared runtime to none).
add_library(idris_llvm_runtime_profile INTERFACE)
target_compile_options(idris_llvm_runtime_profile INTERFACE
	-O3
	${IDRIS_LLVM_BASELINE_CPU}
	${IDRIS_LLVM_RUNTIME_BITCODE_FLAGS}
	${IDRIS_LLVM_STACK_PROBES}
	-ffp-contract=off
	-fno-strict-aliasing
	${IDRIS_LLVM_RUNTIME_SECTIONS}
)
target_compile_definitions(idris_llvm_runtime_profile INTERFACE NDEBUG)

# simdutf builds without the C++ library, with the one encoding the
# runtime calls it for, UTF-8: every implementation's table of virtual
# functions names each kernel it has, so a kernel left in would join every
# program that reaches a string operation. It builds the one implementation
# the target's entry names (IDRIS_LLVM_RUNTIME_SIMDUTF, CMakeLists.txt),
# which the runtime calls directly through its class (Strings/Simd.h), and
# none of the others, so nothing in it chooses an implementation at run
# time or asks the processor what it has.
set(IDRIS_LLVM_SIMDUTF_IMPLEMENTATIONS icelake haswell westmere arm64 ppc64 rvv lsx lasx fallback)
if(NOT IDRIS_LLVM_RUNTIME_SIMDUTF IN_LIST IDRIS_LLVM_SIMDUTF_IMPLEMENTATIONS)
	message(FATAL_ERROR "the target entry names no simdutf implementation of ${IDRIS_LLVM_SIMDUTF_IMPLEMENTATIONS} (IDRIS_LLVM_RUNTIME_SIMDUTF: '${IDRIS_LLVM_RUNTIME_SIMDUTF}')")
endif()
set(IDRIS_LLVM_SIMDUTF_DEFINITIONS
	SIMDUTF_NO_LIBCXX=1
	SIMDUTF_FEATURE_UTF16=0
	SIMDUTF_FEATURE_UTF32=0
	SIMDUTF_FEATURE_ASCII=0
	SIMDUTF_FEATURE_LATIN1=0
	SIMDUTF_FEATURE_BASE64=0
	SIMDUTF_FEATURE_DETECT_ENCODING=0
)
foreach(implementation IN LISTS IDRIS_LLVM_SIMDUTF_IMPLEMENTATIONS)
	string(TOUPPER "${implementation}" upper)
	if(implementation STREQUAL IDRIS_LLVM_RUNTIME_SIMDUTF)
		list(APPEND IDRIS_LLVM_SIMDUTF_DEFINITIONS "SIMDUTF_IMPLEMENTATION_${upper}=1")
	else()
		list(APPEND IDRIS_LLVM_SIMDUTF_DEFINITIONS "SIMDUTF_IMPLEMENTATION_${upper}=0")
	endif()
endforeach()
set(IDRIS_LLVM_SIMDUTF_INCLUDE_DIRECTORIES
	"${IDRIS_LLVM_SIMDUTF}/include"
	"${IDRIS_LLVM_SIMDUTF}/src")

# What every unit of the runtime is told beyond its headers' definitions,
# and so is a unit of it a test compiles (the flags beside each archive,
# idris_rt_c_flags below), but the page and
# which runtime it joins: what code outside the compiled code takes on a
# stack, measured for the target, which the runner adds to a program's and a
# tool's (Start/Runner.cc); the program CPU's features as LLVM names them,
# which the machine a tool runs on must have, since the runtime's native
# code the tool links calls simdutf kernels of those features
# (Start/Runner.cc); the simdutf implementation the runtime calls, its
# header and its class; and what simdutf itself is told.
set(IDRIS_RT_UNIT_DEFINITIONS
	IDRIS_RT_OUTSIDE_STACK_BYTES=${IDRIS_LLVM_OUTSIDE_STACK_BYTES}
	"IDRIS_RT_PROGRAM_CPU_FEATURES=\"${IDRIS_LLVM_PROGRAM_CPU_FEATURES}\""
	"IDRIS_RT_SIMDUTF_HEADER=\"simdutf/${IDRIS_LLVM_RUNTIME_SIMDUTF}/implementation.h\""
	IDRIS_RT_SIMDUTF_CLASS=simdutf::${IDRIS_LLVM_RUNTIME_SIMDUTF}::implementation
	${IDRIS_LLVM_SIMDUTF_DEFINITIONS}
)

# How TARGET compiles the runtime's units: the profile, the warnings, the
# vendored libraries' headers and what they are told; CHECKED is 1 for the
# checked runtime (rt::alloc::checked, Alloc/Alloc.h), 0 for the one every
# program links and the tools'; THREADS names how many threads use its heap
# (rt::alloc::threads): One for a program's runtime, Many for the tools'.
# Each is its archive's fact.
function(idris_rt_compile target checked threads)
	target_include_directories(${target} SYSTEM PRIVATE
		${IDRIS_LLVM_SIMDUTF_INCLUDE_DIRECTORIES}
		"${IDRIS_LLVM_THIRD_PARTY}/fast_float/include"
		"${IDRIS_LLVM_THIRD_PARTY}/ryu"
	)
	target_compile_definitions(${target} PRIVATE
		${IDRIS_RT_UNIT_DEFINITIONS}
		# The target's page size, which every host of the runtime compares
		# with the system's first. The target entry's one number.
		IDRIS_RT_PAGE_SIZE=${IDRIS_LLVM_PAGE_SIZE}
		IDRIS_RT_CHECKED=${checked}
		IDRIS_RT_THREADS=${threads}
	)
	target_link_libraries(${target} PRIVATE idris_llvm_runtime_profile idris_llvm_warnings)
endfunction()

# The allocator, Alloc/Cells.cc: an object of ARCHIVE's own, compiled as
# the archive's units are (CHECKED and THREADS its facts) and linted as
# they are, and the one unit that sees snmalloc's headers and is told its
# one mitigation, so the allocator is compiled once, where its fast paths
# inline into newCell, newBlock and freeCell.
function(idris_rt_allocator archive checked threads)
	add_library(${archive}_allocator OBJECT Alloc/Cells.cc)
	idris_rt_headers(${archive}_allocator PRIVATE)
	idris_rt_compile(${archive}_allocator ${checked} ${threads})
	# snmalloc's one mitigation: a reservation stays inaccessible until
	# snmalloc commits it, so a reservation is address space alone and a
	# commit a strict host refuses is snmalloc's refusal, out of memory
	# (Alloc/Cells.cc).
	target_compile_definitions(${archive}_allocator PRIVATE
		SNMALLOC_CHECK_CLIENT_MITIGATIONS=pal_enforce_access)
	target_link_libraries(${archive}_allocator PRIVATE snmalloc)
	set_target_properties(${archive}_allocator PROPERTIES
		CXX_CLANG_TIDY "$<TARGET_PROPERTY:${archive},CXX_CLANG_TIDY>")
	target_link_libraries(${archive} PRIVATE ${archive}_allocator)
endfunction()

# What a C program that includes idris_rt.h, compiled for ARCHIVE, is
# compiled with, one flag a line, in the file the build writes beside the
# archive, its name with .c-flags for its suffix, where the runner's recipe
# of a program built for the archive reads it (harness/Harness.idr):
# the runtime's include directories, the generated one among them, from the
# one list above (the runtime's tests compile against the ABI), and the
# vendored headers a unit of the runtime includes; what its headers and
# every unit of it are told, from the lists above; and the archive's own
# facts, CHECKED and THREADS, by which idris_rt.h names the record of the
# program and the start of the runtime a unit is compiled for. The page is
# the one thing a test gives itself, since a test builds parts of the
# runtime for another page size.
list(TRANSFORM IDRIS_RT_INCLUDE_DIRECTORIES PREPEND "-I" OUTPUT_VARIABLE IDRIS_RT_C_FLAGS)
foreach(directory IN LISTS IDRIS_LLVM_SIMDUTF_INCLUDE_DIRECTORIES)
	list(APPEND IDRIS_RT_C_FLAGS "-isystem${directory}")
endforeach()
list(APPEND IDRIS_RT_C_FLAGS "-isystem${IDRIS_LLVM_THIRD_PARTY}/fast_float/include"
	"-isystem${IDRIS_LLVM_THIRD_PARTY}/ryu")
foreach(definition IN LISTS IDRIS_RT_HEADER_DEFINITIONS IDRIS_RT_UNIT_DEFINITIONS)
	list(APPEND IDRIS_RT_C_FLAGS "-D${definition}")
endforeach()
function(idris_rt_c_flags archive checked threads)
	set(flags ${IDRIS_RT_C_FLAGS} "-DIDRIS_RT_CHECKED=${checked}" "-DIDRIS_RT_THREADS=${threads}")
	list(JOIN flags "\n" text)
	file(GENERATE
		OUTPUT "$<TARGET_FILE_DIR:${archive}>/$<TARGET_FILE_PREFIX:${archive}>$<TARGET_FILE_BASE_NAME:${archive}>.c-flags"
		CONTENT "${text}\n")
endfunction()

# A runtime archive's facts, CHECKED and THREADS, given once: its units
# compiled with them, its allocator, and the flags a C unit compiled for it
# takes.
function(idris_rt_archive archive checked threads)
	idris_rt_compile(${archive} ${checked} ${threads})
	idris_rt_allocator(${archive} ${checked} ${threads})
	idris_rt_c_flags(${archive} ${checked} ${threads})
endfunction()

# ARCHIVE is a runtime, and a binary links one: CMake refuses a target
# whose links reach two runtime archives, whose members define the same
# symbols with different constants, so a link would take each member from
# whichever it met first.
function(idris_rt_one_per_binary archive)
	set_target_properties(${archive} PROPERTIES INTERFACE_IDRIS_RT ${archive}
		COMPATIBLE_INTERFACE_STRING IDRIS_RT)
endfunction()

# Vendored code: compiled outside our warning set and the lint graph,
# simdutf from its export.
add_library(idris_rt_simdutf OBJECT "${IDRIS_LLVM_SIMDUTF}/src/simdutf.cpp")
target_include_directories(idris_rt_simdutf SYSTEM PRIVATE ${IDRIS_LLVM_SIMDUTF_INCLUDE_DIRECTORIES})
target_compile_definitions(idris_rt_simdutf PRIVATE ${IDRIS_LLVM_SIMDUTF_DEFINITIONS})
target_link_libraries(idris_rt_simdutf PRIVATE idris_llvm_runtime_profile)

# Ryu's shortest digits, which Doubles/Printing.cc wraps; C, unmodified.
add_library(idris_rt_ryu OBJECT "${IDRIS_LLVM_THIRD_PARTY}/ryu/ryu/d2s.c")
target_include_directories(idris_rt_ryu SYSTEM PRIVATE "${IDRIS_LLVM_THIRD_PARTY}/ryu")
target_link_libraries(idris_rt_ryu PRIVATE idris_llvm_runtime_profile)

add_library(idris_rt STATIC
	${IDRIS_RT_SOURCES}
	$<TARGET_OBJECTS:idris_rt_simdutf>
	$<TARGET_OBJECTS:idris_rt_ryu>
)
idris_rt_headers(idris_rt PUBLIC)
idris_rt_archive(idris_rt 0 One)
idris_rt_one_per_binary(idris_rt)

# The checked runtime: the same units, in which a cell that dies keeps its
# memory with its header marked, a count operation on such a cell ends the
# program as the runtime's internal error, and so does a cell still live
# when main returns (Alloc/Alloc.h). Nothing links it by default: a test
# compiles a program with it (--runtime, the object core prepares
# from it) to find the double releases, dangling references and leaks the
# shipped runtime, which counts nothing, cannot see.
add_library(idris_rt_checked STATIC
	${IDRIS_RT_SOURCES}
	$<TARGET_OBJECTS:idris_rt_simdutf>
	$<TARGET_OBJECTS:idris_rt_ryu>
)
idris_rt_headers(idris_rt_checked PRIVATE)
idris_rt_archive(idris_rt_checked 1 One)
idris_rt_one_per_binary(idris_rt_checked)
set_target_properties(idris_rt_checked PROPERTIES CXX_CLANG_TIDY ""
	ARCHIVE_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}")

# The tools' runtime: the same units built for many threads, each thread
# with its own allocator, and one unit more, the entry points that start a
# tool's other threads (Start/Threads.cc), which no program's runtime has
# and which the lint graph reads as it reads the units idris_rt compiles.
# idris-llvm, its sibling tools and the unit tests link its native code,
# where the folders call it on MLIR's worker threads; no program links it.
add_library(idris_rt_thread_starts OBJECT Start/Threads.cc)
idris_rt_headers(idris_rt_thread_starts PRIVATE)
idris_rt_compile(idris_rt_thread_starts 0 Many)
add_library(idris_rt_threads STATIC
	${IDRIS_RT_SOURCES}
	$<TARGET_OBJECTS:idris_rt_thread_starts>
	$<TARGET_OBJECTS:idris_rt_simdutf>
	$<TARGET_OBJECTS:idris_rt_ryu>
)
idris_rt_headers(idris_rt_threads PUBLIC)
idris_rt_archive(idris_rt_threads 0 Many)
idris_rt_one_per_binary(idris_rt_threads)
# Its bigs call GMP, so whatever links it links GMP.
target_link_libraries(idris_rt_threads INTERFACE ${IDRIS_LLVM_GMP})
set_target_properties(idris_rt_threads PROPERTIES CXX_CLANG_TIDY ""
	ARCHIVE_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}")

# The same number for the tests, which build parts of the runtime for
# another page size and must not assume this one (tests/page-size-mismatch).
file(CONFIGURE OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/page-size" CONTENT "${IDRIS_LLVM_PAGE_SIZE}\n")
# The library calls code generation makes for the target, as C names (the
# entry's symbol prefix is a separate fact): the copy and fill functions
# every target calls, then the target entry's IDRIS_LLVM_CODEGEN_LIBRARY_CALLS
# (what LLVM's code for the target calls beyond them). The e2e tests read it
# (harness/lib/heap.sh) to allow a program's object exactly the calls its code
# generation makes, so the list lives in the target entry and nowhere else.
set(IDRIS_LLVM_CODEGEN_SYMBOLS "")
foreach(codegen_call memcpy memset memmove ${IDRIS_LLVM_CODEGEN_LIBRARY_CALLS})
	string(APPEND IDRIS_LLVM_CODEGEN_SYMBOLS "${codegen_call}\n")
endforeach()
file(WRITE "${CMAKE_CURRENT_BINARY_DIR}/codegen-symbols" "${IDRIS_LLVM_CODEGEN_SYMBOLS}")
# The prefix the object format puts before a C name ("_" on Mach-O), which
# a test takes off a symbol the linker tool prints (harness/lib/heap.sh).
file(CONFIGURE OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/symbol-prefix"
	CONTENT "${IDRIS_LLVM_SYMBOL_PREFIX}\n")
# The baseline CPU's flags and its features, one a line, which tests
# compile runtime members with (harness/lib/heap.sh, runtime_fact).
list(JOIN IDRIS_LLVM_BASELINE_CPU "\n" IDRIS_LLVM_BASELINE_CPU_TEXT)
file(CONFIGURE OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/baseline-cpu-flags"
	CONTENT "${IDRIS_LLVM_BASELINE_CPU_TEXT}\n")
string(REPLACE "," "\n" IDRIS_LLVM_BASELINE_FEATURES_TEXT "${IDRIS_LLVM_BASELINE_CPU_FEATURES}")
file(CONFIGURE OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/baseline-cpu-features"
	CONTENT "${IDRIS_LLVM_BASELINE_FEATURES_TEXT}\n")

set_target_properties(idris_rt_simdutf PROPERTIES CXX_CLANG_TIDY "")
set_target_properties(idris_rt_ryu PROPERTIES C_CLANG_TIDY "")
set_target_properties(idris_rt PROPERTIES ARCHIVE_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}")

# Optional Google TPU PJRT dynamic loader bridge (`dlopen("libtpu.so")`),
# kept separate from `idris_rt` so pure CPU executables link zero `dlopen` refs.
add_library(idris_rt_tpu STATIC Tpu/Pjrt.cc)
idris_rt_headers(idris_rt_tpu PUBLIC)
target_compile_options(idris_rt_tpu PRIVATE -O3 ${IDRIS_LLVM_BASELINE_CPU} -ffp-contract=off -UNDEBUG)
target_link_libraries(idris_rt_tpu PRIVATE idris_llvm_warnings)
set_target_properties(idris_rt_tpu PROPERTIES CXX_CLANG_TIDY ""
	ARCHIVE_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}")

# The standalone Metal runner uses the pinned C++ driver for Objective-C++
# too. Only this optional executable needs ARC and the Apple frameworks.
if(APPLE)
	add_executable(idris-ml-run EXCLUDE_FROM_ALL Ml/Main.mm Ml/MetalSession.mm Ml/Plan.cc)
	set_source_files_properties(Ml/Main.mm Ml/MetalSession.mm PROPERTIES COMPILE_OPTIONS "-fobjc-arc")
	target_compile_options(idris-ml-run PRIVATE -O2 ${IDRIS_LLVM_BASELINE_CPU} -ffp-contract=off -UNDEBUG)
	target_link_options(idris-ml-run PRIVATE -nostdlib++)
	target_link_libraries(idris-ml-run PRIVATE idris_llvm_warnings
		"${toolchain_toolchain}/llvm/lib/libc++.a" "${toolchain_toolchain}/llvm/lib/libc++abi.a"
		"-framework Foundation" "-framework Metal" objc)
endif()

# Optional freestanding shared-nothing shard runtime (`idris_rt_shard_*`),
# kept separate from `idris_rt` so single-threaded user binaries link zero
# `pthread` symbols and `idris_rt_link_check` stays untouched.
add_library(idris_rt_shard STATIC Shard/Shard.cc)
idris_rt_headers(idris_rt_shard PUBLIC)
target_compile_options(idris_rt_shard PRIVATE -O3 ${IDRIS_LLVM_BASELINE_CPU} -ffp-contract=off -UNDEBUG)
target_link_libraries(idris_rt_shard PRIVATE idris_llvm_warnings)
if(CMAKE_SYSTEM_NAME STREQUAL "Linux")
	target_link_libraries(idris_rt_shard INTERFACE pthread)
endif()
set_target_properties(idris_rt_shard PROPERTIES CXX_CLANG_TIDY ""
	ARCHIVE_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}")

# idris-llvm links these runtime archives directly (no C++ core wrapper).
set(IDRIS_LLVM_RUNTIME_ARCHIVE "${CMAKE_CURRENT_BINARY_DIR}/libidris_rt.a" PARENT_SCOPE)
set(IDRIS_LLVM_CHECKED_RUNTIME_ARCHIVE "${CMAKE_CURRENT_BINARY_DIR}/libidris_rt_checked.a" PARENT_SCOPE)
set(IDRIS_LLVM_RUNTIME_FACTS "${CMAKE_CURRENT_BINARY_DIR}" PARENT_SCOPE)

# The link check. Every member of the archive is linked into one
# executable of the target with no C++ library and no unwinder, so a
# reference to the C++ runtime is an undefined symbol and fails the link.
# The archive check then refuses weak references to it, which a link
# accepts, and static constructors, which idris-llvm refuses.
add_executable(idris_rt_link_check link_check.c)
target_link_libraries(idris_rt_link_check PRIVATE "$<LINK_LIBRARY:WHOLE_ARCHIVE,idris_rt>" ${IDRIS_LLVM_GMP})
target_link_options(idris_rt_link_check PRIVATE ${IDRIS_LLVM_EXECUTABLE_FLAGS} ${IDRIS_LLVM_NO_UNWINDER})

# The sections of an object that hold thread-local storage, one a line,
# which a program's object may not have (harness/Universal.idr), as its
# runtime may not (the archive check, below): a program runs on one thread.
list(JOIN IDRIS_LLVM_THREAD_LOCAL_SECTIONS "\n" IDRIS_LLVM_THREAD_LOCAL_SECTIONS_LINES)
file(CONFIGURE OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/thread-local-sections"
	CONTENT "${IDRIS_LLVM_THREAD_LOCAL_SECTIONS_LINES}\n")

# The archive check with the target entry's spellings of the object format:
# check-archive ARCHIVE [STAMP] (tests/runtime-archive-check runs
# it too).
set(IDRIS_LLVM_CHECK_ARCHIVE "${CMAKE_CURRENT_BINARY_DIR}/check-archive")
list(JOIN IDRIS_LLVM_CONSTRUCTOR_SECTIONS " " IDRIS_LLVM_CONSTRUCTOR_SECTIONS_TEXT)
list(JOIN IDRIS_LLVM_THREAD_LOCAL_SECTIONS " " IDRIS_LLVM_THREAD_LOCAL_SECTIONS_TEXT)
file(CONFIGURE OUTPUT "${IDRIS_LLVM_CHECK_ARCHIVE}" CONTENT [=[#!/bin/sh
# Generated by CMake from the target entry (CMakeLists.txt): the archive
# check with the target's symbol prefix, constructor sections and
# thread-local sections.
exec sh '@CMAKE_CURRENT_SOURCE_DIR@/check-archive.sh' '@CMAKE_NM@' '@CMAKE_OBJDUMP@' \
  '@IDRIS_LLVM_SYMBOL_PREFIX@' '@IDRIS_LLVM_CONSTRUCTOR_SECTIONS_TEXT@' \
  '@IDRIS_LLVM_THREAD_LOCAL_SECTIONS_TEXT@' "$@"
]=] @ONLY)
# Its stamp names what it is, the runtime archive verified, and never a
# runtime: the checked runtime is libidris_rt_checked.a, prepared as
# core/idris_rt_checked.o.
add_custom_command(
	OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/idris_rt-archive.verified"
	COMMAND sh "${IDRIS_LLVM_CHECK_ARCHIVE}" "$<TARGET_FILE:idris_rt>"
		"${CMAKE_CURRENT_BINARY_DIR}/idris_rt-archive.verified"
	DEPENDS idris_rt idris_rt_link_check "${CMAKE_CURRENT_SOURCE_DIR}/check-archive.sh"
		"${IDRIS_LLVM_CHECK_ARCHIVE}"
	COMMENT "Checking the runtime for C++ runtime references, static constructors and thread-local storage"
	VERBATIM
)
add_custom_target(idris_rt_check ALL DEPENDS "${CMAKE_CURRENT_BINARY_DIR}/idris_rt-archive.verified")
