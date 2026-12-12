# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Plugin loading and Apple frameworks belong to device hosts. Programs that
# only link the freestanding runtime pull in neither host nor its C++ ABI.
function(idris_device_host target)
	target_include_directories(${target} PUBLIC "${CMAKE_CURRENT_SOURCE_DIR}")
	target_compile_options(${target} PRIVATE ${IDRIS_LLVM_BASELINE_CPU} -ffp-contract=off -UNDEBUG)
	target_link_libraries(${target} PRIVATE idris_llvm_warnings)
	target_link_options(${target} INTERFACE -nostdlib++)
	target_link_libraries(${target} INTERFACE
		"${toolchain_toolchain}/llvm/lib/libc++.a"
		"${toolchain_toolchain}/llvm/lib/libc++abi.a")
	set_target_properties(${target} PROPERTIES
		ARCHIVE_OUTPUT_DIRECTORY "${PROJECT_BINARY_DIR}/runtime")
endfunction()

add_library(idris_rt_tpu STATIC Tpu/Pjrt.cc)
idris_device_host(idris_rt_tpu)
target_compile_options(idris_rt_tpu PRIVATE -O3)
target_link_libraries(idris_rt_tpu PRIVATE ${CMAKE_DL_LIBS})

if(APPLE)
	add_library(idris_ml_metal STATIC EXCLUDE_FROM_ALL
		Ml/Runner.mm Ml/MetalSession.mm Ml/Plan.cc)
	idris_device_host(idris_ml_metal)
	set_source_files_properties(Ml/Runner.mm Ml/MetalSession.mm
		PROPERTIES COMPILE_OPTIONS "-fobjc-arc")
	target_compile_options(idris_ml_metal PRIVATE -O2)
	target_link_libraries(idris_ml_metal INTERFACE
		"-framework Foundation" "-framework Metal" objc)

	add_executable(idris-ml-run EXCLUDE_FROM_ALL Ml/Main.c)
	target_compile_options(idris-ml-run PRIVATE -O2 ${IDRIS_LLVM_BASELINE_CPU} -UNDEBUG)
	target_link_libraries(idris-ml-run PRIVATE idris_ml_metal idris_llvm_warnings)
	set_target_properties(idris-ml-run PROPERTIES
		RUNTIME_OUTPUT_DIRECTORY "${PROJECT_BINARY_DIR}/runtime")
endif()
