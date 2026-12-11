// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Freestanding TPU PJRT runtime bridge (`dlopen("libtpu.so")` -> `GetPjrtApi()`).
// Minimal self-contained OpenXLA C PJRT ABI + C ABI entry points for UOp `OpExtCall`.
#ifndef IDRIS_TPU_PJRT_H
#define IDRIS_TPU_PJRT_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#ifdef __cplusplus
#define PJRT_STRUCT_SIZE(T, last) (offsetof(T, last) + sizeof(T::last))
#else
#define PJRT_STRUCT_SIZE(T, last) (offsetof(T, last) + sizeof(((T*)0)->last))
#endif
#define PJRT_HDR size_t struct_size; PJRT_Extension_Base* extension_start

typedef struct PJRT_Error PJRT_Error; typedef struct PJRT_Event PJRT_Event;
typedef struct PJRT_Client PJRT_Client; typedef struct PJRT_Device PJRT_Device;
typedef struct PJRT_Memory PJRT_Memory; typedef struct PJRT_LoadedExecutable PJRT_LoadedExecutable;
typedef struct PJRT_Buffer PJRT_Buffer; typedef struct PJRT_Buffer_MemoryLayout PJRT_Buffer_MemoryLayout;
typedef struct PJRT_Extension_Base { size_t struct_size; int32_t type; struct PJRT_Extension_Base* next; } PJRT_Extension_Base;
typedef struct PJRT_Api_Version { PJRT_HDR; int major_version, minor_version; } PJRT_Api_Version;

typedef enum PJRT_Buffer_Type {
  PJRT_Buffer_Type_INVALID = 0, PJRT_Buffer_Type_PRED = 1,
  PJRT_Buffer_Type_S8 = 2, PJRT_Buffer_Type_S16 = 3, PJRT_Buffer_Type_S32 = 4, PJRT_Buffer_Type_S64 = 5,
  PJRT_Buffer_Type_U8 = 6, PJRT_Buffer_Type_U16 = 7, PJRT_Buffer_Type_U32 = 8, PJRT_Buffer_Type_U64 = 9,
  PJRT_Buffer_Type_F16 = 10, PJRT_Buffer_Type_F32 = 11, PJRT_Buffer_Type_F64 = 12, PJRT_Buffer_Type_BF16 = 13
} PJRT_Buffer_Type;

typedef enum PJRT_HostBufferSemantics {
  PJRT_HostBufferSemantics_kImmutableOnlyDuringCall = 0,
  PJRT_HostBufferSemantics_kImmutableUntilTransferCompletes = 1,
  PJRT_HostBufferSemantics_kImmutableZeroCopy = 2,
  PJRT_HostBufferSemantics_kMutableZeroCopy = 3
} PJRT_HostBufferSemantics;

typedef struct PJRT_Error_Destroy_Args { PJRT_HDR; PJRT_Error* error; } PJRT_Error_Destroy_Args;
typedef struct PJRT_Error_Message_Args { PJRT_HDR; const PJRT_Error* error; const char* message; size_t message_size; } PJRT_Error_Message_Args;
typedef struct PJRT_Plugin_Initialize_Args { PJRT_HDR; } PJRT_Plugin_Initialize_Args;
typedef struct PJRT_Event_Destroy_Args { PJRT_HDR; PJRT_Event* event; } PJRT_Event_Destroy_Args;
typedef struct PJRT_Event_Await_Args { PJRT_HDR; PJRT_Event* event; } PJRT_Event_Await_Args;
typedef struct PJRT_Client_Create_Args {
  PJRT_HDR; const void* create_options; size_t num_options;
  void *kv_get_callback, *kv_get_user_arg, *kv_put_callback, *kv_put_user_arg;
  PJRT_Client* client;
} PJRT_Client_Create_Args;
typedef struct PJRT_Client_Destroy_Args { PJRT_HDR; PJRT_Client* client; } PJRT_Client_Destroy_Args;
typedef struct PJRT_Client_AddressableDevices_Args {
  PJRT_HDR; PJRT_Client* client; PJRT_Device* const* addressable_devices; size_t num_addressable_devices;
} PJRT_Client_AddressableDevices_Args;
typedef struct PJRT_Program { PJRT_HDR; char* code; size_t code_size; const char* format; size_t format_size; } PJRT_Program;
typedef struct PJRT_Client_Compile_Args {
  PJRT_HDR; PJRT_Client* client; const PJRT_Program* program;
  const char* compile_options; size_t compile_options_size; PJRT_LoadedExecutable* executable;
} PJRT_Client_Compile_Args;
typedef struct PJRT_Client_BufferFromHostBuffer_Args {
  PJRT_HDR; PJRT_Client* client; const void* data; PJRT_Buffer_Type type;
  const int64_t* dims; size_t num_dims; const int64_t* byte_strides; size_t num_byte_strides;
  PJRT_HostBufferSemantics host_buffer_semantics;
  PJRT_Device* device; PJRT_Memory* memory; PJRT_Buffer_MemoryLayout* device_layout;
  PJRT_Event* done_with_host_buffer; PJRT_Buffer* buffer;
} PJRT_Client_BufferFromHostBuffer_Args;
typedef struct PJRT_LoadedExecutable_Destroy_Args { PJRT_HDR; PJRT_LoadedExecutable* executable; } PJRT_LoadedExecutable_Destroy_Args;
typedef struct PJRT_ExecuteOptions {
  PJRT_HDR; void** send_callbacks; void** recv_callbacks; size_t num_send_ops, num_recv_ops; int launch_id;
} PJRT_ExecuteOptions;
typedef struct PJRT_LoadedExecutable_Execute_Args {
  PJRT_HDR; PJRT_LoadedExecutable* executable; PJRT_ExecuteOptions* options;
  PJRT_Buffer* const* const* argument_lists; size_t num_devices, num_args;
  PJRT_Buffer*** output_lists; PJRT_Event** device_complete_events; PJRT_Device* execute_device;
} PJRT_LoadedExecutable_Execute_Args;
typedef struct PJRT_Buffer_Destroy_Args { PJRT_HDR; PJRT_Buffer* buffer; } PJRT_Buffer_Destroy_Args;
typedef struct PJRT_Buffer_ToHostBuffer_Args {
  PJRT_HDR; PJRT_Buffer* src; PJRT_Buffer_MemoryLayout* host_layout; void* dst; size_t dst_size; PJRT_Event* event;
} PJRT_Buffer_ToHostBuffer_Args;

// Exact OpenXLA PJRT_Api function-table slot layout (slots 1..71).
typedef struct PJRT_Api {
  PJRT_HDR; PJRT_Api_Version pjrt_api_version;
  void (*PJRT_Error_Destroy)(PJRT_Error_Destroy_Args*);
  void (*PJRT_Error_Message)(PJRT_Error_Message_Args*);
  void* r03; PJRT_Error* (*PJRT_Plugin_Initialize)(PJRT_Plugin_Initialize_Args*);
  void* r05; PJRT_Error* (*PJRT_Event_Destroy)(PJRT_Event_Destroy_Args*);
  void* r07_08[2]; PJRT_Error* (*PJRT_Event_Await)(PJRT_Event_Await_Args*);
  void* r10; PJRT_Error* (*PJRT_Client_Create)(PJRT_Client_Create_Args*);
  PJRT_Error* (*PJRT_Client_Destroy)(PJRT_Client_Destroy_Args*);
  void* r13_16[4]; PJRT_Error* (*PJRT_Client_AddressableDevices)(PJRT_Client_AddressableDevices_Args*);
  void* r18_20[3]; PJRT_Error* (*PJRT_Client_Compile)(PJRT_Client_Compile_Args*);
  void* r22; PJRT_Error* (*PJRT_Client_BufferFromHostBuffer)(PJRT_Client_BufferFromHostBuffer_Args*);
  void* r24_50[27]; PJRT_Error* (*PJRT_LoadedExecutable_Destroy)(PJRT_LoadedExecutable_Destroy_Args*);
  void* r52_55[4]; PJRT_Error* (*PJRT_LoadedExecutable_Execute)(PJRT_LoadedExecutable_Execute_Args*);
  void* r57_58[2]; PJRT_Error* (*PJRT_Buffer_Destroy)(PJRT_Buffer_Destroy_Args*);
  void* r60_70[11]; PJRT_Error* (*PJRT_Buffer_ToHostBuffer)(PJRT_Buffer_ToHostBuffer_Args*);
} PJRT_Api;

typedef const PJRT_Api* (*PJRT_GetApiFn)(void);

typedef enum IdrisTpuStatus {
  IDRIS_TPU_OK = 0, IDRIS_TPU_ERR_INVALID_ARG = 1, IDRIS_TPU_ERR_DLOPEN = 2,
  IDRIS_TPU_ERR_MISSING_SYM = 3, IDRIS_TPU_ERR_ABI_INCOMPAT = 4,
  IDRIS_TPU_ERR_NO_DEVICE = 5, IDRIS_TPU_ERR_PJRT = 6, IDRIS_TPU_ERR_OOM = 7
} IdrisTpuStatus;

typedef PJRT_Buffer_Type IdrisTpuDType;
typedef struct IdrisTpuHandle IdrisTpuHandle;
typedef struct IdrisTpuExecutable IdrisTpuExecutable;
typedef struct IdrisTpuBuffer IdrisTpuBuffer;

IdrisTpuHandle* idris_tpu_init(const char* libtpu_path);
void idris_tpu_shutdown(IdrisTpuHandle* handle);
IdrisTpuExecutable* idris_tpu_compile_stablehlo(IdrisTpuHandle* handle, const char* mlir_text, size_t mlir_len);
void idris_tpu_executable_free(IdrisTpuExecutable* exec_handle);
IdrisTpuBuffer* idris_tpu_hbm_upload(IdrisTpuHandle* handle, const void* host_data, IdrisTpuDType dtype, const int64_t* dims, size_t num_dims);
IdrisTpuStatus idris_tpu_hbm_download(IdrisTpuBuffer* buf, void* host_dst, size_t dst_bytes);
void idris_tpu_buffer_free(IdrisTpuBuffer* buf);
IdrisTpuStatus idris_tpu_execute(IdrisTpuExecutable* exec_handle, IdrisTpuBuffer* const* in_bufs, size_t n_in, IdrisTpuBuffer** out_bufs, size_t n_out);
IdrisTpuStatus idris_tpu_last_status(void);
const char* idris_tpu_last_error(void);
size_t idris_tpu_device_count(const IdrisTpuHandle* handle);

#ifdef __cplusplus
}
#endif
#endif  // IDRIS_TPU_PJRT_H
