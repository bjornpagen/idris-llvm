// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#include "Tpu/Pjrt.h"

#include <cassert>
#include <cstdio>
#include <cstring>
#include <dlfcn.h>
#include <new>

namespace {

static_assert(sizeof(void*) == 8 && offsetof(PJRT_Api, PJRT_Error_Destroy) == 40 &&
              offsetof(PJRT_Api, PJRT_Client_Create) == 40 + 10 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Client_Compile) == 40 + 20 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Client_BufferFromHostBuffer) == 40 + 22 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_LoadedExecutable_Execute) == 40 + 55 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Buffer_Destroy) == 40 + 58 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Buffer_ToHostBuffer) == 40 + 70 * sizeof(void*));

thread_local IdrisTpuStatus g_status = IDRIS_TPU_OK;
thread_local char g_err[512] = "";

IdrisTpuStatus setErr(IdrisTpuStatus st, const char* msg) noexcept {
  g_status = st;
  std::snprintf(g_err, sizeof(g_err), "%s", msg ? msg : "");
  return st;
}
void clearErr() noexcept { g_status = IDRIS_TPU_OK; g_err[0] = '\0'; }

void freeErr(const PJRT_Api* api, PJRT_Error* err) noexcept {
  if (!err) return;
  assert(api && api->PJRT_Error_Destroy);
  PJRT_Error_Destroy_Args a{sizeof(a), nullptr, err};
  api->PJRT_Error_Destroy(&a);
}

IdrisTpuStatus consumeErr(const PJRT_Api* api, PJRT_Error* err) noexcept {
  if (!err) return IDRIS_TPU_OK;
  if (api->PJRT_Error_Message) {
    PJRT_Error_Message_Args ma{sizeof(ma), nullptr, err, nullptr, 0};
    api->PJRT_Error_Message(&ma);
    size_t n = ma.message ? (ma.message_size < sizeof(g_err) ? ma.message_size : sizeof(g_err) - 1) : 0;
    if (n) std::memcpy(g_err, ma.message, n);
    g_err[n] = '\0'; g_status = IDRIS_TPU_ERR_PJRT;
  } else {
    setErr(IDRIS_TPU_ERR_PJRT, "PJRT call failed");
  }
  freeErr(api, err);
  return IDRIS_TPU_ERR_PJRT;
}

template <class Args, class Fn, class Ptr>
void pjrtDestroy(const PJRT_Api* api, Fn fn, Ptr* p) noexcept {
  if (!p) return;
  Args a{sizeof(Args), nullptr, p};
  freeErr(api, fn(&a));
}

IdrisTpuStatus awaitEvent(const PJRT_Api* api, PJRT_Event* ev) noexcept {
  if (!ev) return IDRIS_TPU_OK;
  PJRT_Event_Await_Args aa{sizeof(aa), nullptr, ev};
  IdrisTpuStatus st = consumeErr(api, api->PJRT_Event_Await(&aa));
  PJRT_Event_Destroy_Args da{sizeof(da), nullptr, ev};
  if (PJRT_Error* de = api->PJRT_Event_Destroy(&da))
    st = (st == IDRIS_TPU_OK) ? consumeErr(api, de) : (freeErr(api, de), st);
  return st;
}

bool apiComplete(const PJRT_Api* a) noexcept {
  return a && a->struct_size >= sizeof(PJRT_Api) && a->PJRT_Error_Destroy &&
         a->PJRT_Event_Destroy && a->PJRT_Event_Await && a->PJRT_Client_Create &&
         a->PJRT_Client_Destroy && a->PJRT_Client_AddressableDevices && a->PJRT_Client_Compile &&
         a->PJRT_Client_BufferFromHostBuffer && a->PJRT_LoadedExecutable_Destroy &&
         a->PJRT_LoadedExecutable_Execute && a->PJRT_Buffer_Destroy && a->PJRT_Buffer_ToHostBuffer;
}

struct BufScratch {
  PJRT_Buffer* stk[64]; PJRT_Buffer** ptr = nullptr; size_t n = 0;
  bool alloc(size_t c) noexcept { n = c; ptr = c <= 64 ? stk : new (std::nothrow) PJRT_Buffer*[c]; return ptr != nullptr; }
  ~BufScratch() { if (n > 64) delete[] ptr; }
};

}  // namespace

struct IdrisTpuHandle { void* dl; const PJRT_Api* api; PJRT_Client* client; PJRT_Device* dev0; size_t num_devs; };
struct IdrisTpuExecutable { IdrisTpuHandle* owner; PJRT_LoadedExecutable* raw; };
struct IdrisTpuBuffer { IdrisTpuHandle* owner; PJRT_Buffer* raw; };

extern "C" {

IdrisTpuHandle* idris_tpu_init(const char* libtpu_path) {
  clearErr();
  void* dl = dlopen((libtpu_path && libtpu_path[0]) ? libtpu_path : "libtpu.so", RTLD_NOW | RTLD_LOCAL);
  if (!dl) { setErr(IDRIS_TPU_ERR_DLOPEN, dlerror()); return nullptr; }
  const PJRT_Api* api = nullptr; PJRT_Client* client = nullptr;
  auto fail = [&](IdrisTpuStatus st, const char* msg) -> IdrisTpuHandle* {
    if (client) pjrtDestroy<PJRT_Client_Destroy_Args>(api, api->PJRT_Client_Destroy, client);
    dlclose(dl);
    if (g_status == IDRIS_TPU_OK) setErr(st, msg);
    return nullptr;
  };
  auto get_api = reinterpret_cast<PJRT_GetApiFn>(dlsym(dl, "GetPjrtApi"));
  if (!get_api) return fail(IDRIS_TPU_ERR_MISSING_SYM, "missing GetPjrtApi");
  api = get_api();
  if (!apiComplete(api)) return fail(IDRIS_TPU_ERR_ABI_INCOMPAT, "incomplete PJRT_Api");
  if (api->PJRT_Plugin_Initialize) {
    PJRT_Plugin_Initialize_Args pa{sizeof(pa), nullptr};
    if (consumeErr(api, api->PJRT_Plugin_Initialize(&pa)) != IDRIS_TPU_OK) return fail(IDRIS_TPU_ERR_PJRT, "init failed");
  }
  PJRT_Client_Create_Args ca{}; ca.struct_size = PJRT_STRUCT_SIZE(PJRT_Client_Create_Args, client);
  if (consumeErr(api, api->PJRT_Client_Create(&ca)) != IDRIS_TPU_OK || !ca.client)
    return fail(IDRIS_TPU_ERR_PJRT, "null PJRT_Client");
  client = ca.client;
  PJRT_Client_AddressableDevices_Args da{sizeof(da), nullptr, client, nullptr, 0};
  if (consumeErr(api, api->PJRT_Client_AddressableDevices(&da)) != IDRIS_TPU_OK ||
      da.num_addressable_devices == 0 || !da.addressable_devices)
    return fail(IDRIS_TPU_ERR_NO_DEVICE, "no addressable TPU devices");
  auto* h = new (std::nothrow) IdrisTpuHandle{dl, api, client, da.addressable_devices[0], da.num_addressable_devices};
  return h ? h : fail(IDRIS_TPU_ERR_OOM, "out of memory");
}

void idris_tpu_shutdown(IdrisTpuHandle* handle) {
  if (!handle) return;
  pjrtDestroy<PJRT_Client_Destroy_Args>(handle->api, handle->api->PJRT_Client_Destroy, handle->client);
  if (handle->dl) dlclose(handle->dl);
  delete handle;
}

IdrisTpuExecutable* idris_tpu_compile_stablehlo(IdrisTpuHandle* handle, const char* mlir_text, size_t mlir_len) {
  clearErr();
  if (!handle || !mlir_text || mlir_len == 0) { setErr(IDRIS_TPU_ERR_INVALID_ARG, "invalid compile args"); return nullptr; }
  PJRT_Program prog{sizeof(prog), nullptr, const_cast<char*>(mlir_text), mlir_len, "mlir", 4};
  PJRT_Client_Compile_Args ca{sizeof(ca), nullptr, handle->client, &prog, nullptr, 0, nullptr};
  if (consumeErr(handle->api, handle->api->PJRT_Client_Compile(&ca)) != IDRIS_TPU_OK || !ca.executable) return nullptr;
  auto* ex = new (std::nothrow) IdrisTpuExecutable{handle, ca.executable};
  if (!ex) {
    pjrtDestroy<PJRT_LoadedExecutable_Destroy_Args>(handle->api, handle->api->PJRT_LoadedExecutable_Destroy, ca.executable);
    setErr(IDRIS_TPU_ERR_OOM, "out of memory");
  }
  return ex;
}

void idris_tpu_executable_free(IdrisTpuExecutable* exec_handle) {
  if (!exec_handle) return;
  pjrtDestroy<PJRT_LoadedExecutable_Destroy_Args>(exec_handle->owner->api, exec_handle->owner->api->PJRT_LoadedExecutable_Destroy, exec_handle->raw);
  delete exec_handle;
}

IdrisTpuBuffer* idris_tpu_hbm_upload(
    IdrisTpuHandle* handle, const void* host_data, IdrisTpuDType dtype, const int64_t* dims, size_t num_dims) {
  clearErr();
  if (!handle || !host_data || (num_dims > 0 && !dims) || dtype < PJRT_Buffer_Type_PRED || dtype > PJRT_Buffer_Type_BF16) {
    setErr(IDRIS_TPU_ERR_INVALID_ARG, "invalid upload args"); return nullptr;
  }
  PJRT_Client_BufferFromHostBuffer_Args ba{};
  ba.struct_size = PJRT_STRUCT_SIZE(PJRT_Client_BufferFromHostBuffer_Args, buffer);
  ba.client = handle->client; ba.data = host_data; ba.type = dtype; ba.dims = dims; ba.num_dims = num_dims;
  ba.host_buffer_semantics = PJRT_HostBufferSemantics_kImmutableUntilTransferCompletes; ba.device = handle->dev0;
  if (consumeErr(handle->api, handle->api->PJRT_Client_BufferFromHostBuffer(&ba)) != IDRIS_TPU_OK) return nullptr;
  if (awaitEvent(handle->api, ba.done_with_host_buffer) != IDRIS_TPU_OK || !ba.buffer) {
    pjrtDestroy<PJRT_Buffer_Destroy_Args>(handle->api, handle->api->PJRT_Buffer_Destroy, ba.buffer);
    return nullptr;
  }
  auto* b = new (std::nothrow) IdrisTpuBuffer{handle, ba.buffer};
  if (!b) { pjrtDestroy<PJRT_Buffer_Destroy_Args>(handle->api, handle->api->PJRT_Buffer_Destroy, ba.buffer); setErr(IDRIS_TPU_ERR_OOM, "out of memory"); }
  return b;
}

IdrisTpuStatus idris_tpu_hbm_download(IdrisTpuBuffer* buf, void* host_dst, size_t dst_bytes) {
  clearErr();
  if (!buf || !buf->owner || !buf->raw || !host_dst || dst_bytes == 0)
    return setErr(IDRIS_TPU_ERR_INVALID_ARG, "invalid download args");
  PJRT_Buffer_ToHostBuffer_Args ta{sizeof(ta), nullptr, buf->raw, nullptr, host_dst, dst_bytes, nullptr};
  if (consumeErr(buf->owner->api, buf->owner->api->PJRT_Buffer_ToHostBuffer(&ta)) != IDRIS_TPU_OK) return g_status;
  return awaitEvent(buf->owner->api, ta.event);
}

void idris_tpu_buffer_free(IdrisTpuBuffer* buf) {
  if (!buf) return;
  pjrtDestroy<PJRT_Buffer_Destroy_Args>(buf->owner->api, buf->owner->api->PJRT_Buffer_Destroy, buf->raw);
  delete buf;
}

IdrisTpuStatus idris_tpu_execute(
    IdrisTpuExecutable* exec_handle, IdrisTpuBuffer* const* in_bufs, size_t n_in, IdrisTpuBuffer** out_bufs, size_t n_out) {
  clearErr();
  if (!exec_handle || !exec_handle->owner || !exec_handle->raw || (n_in > 0 && !in_bufs) || (n_out > 0 && !out_bufs))
    return setErr(IDRIS_TPU_ERR_INVALID_ARG, "invalid execute args");
  IdrisTpuHandle* h = exec_handle->owner;
  BufScratch in_s, out_s;
  if (!in_s.alloc(n_in) || !out_s.alloc(n_out)) return setErr(IDRIS_TPU_ERR_OOM, "out of memory");
  for (size_t i = 0; i < n_in; ++i) {
    if (!in_bufs[i] || in_bufs[i]->owner != h || !in_bufs[i]->raw) return setErr(IDRIS_TPU_ERR_INVALID_ARG, "bad input buffer");
    in_s.ptr[i] = in_bufs[i]->raw;
  }
  for (size_t i = 0; i < n_out; ++i) out_s.ptr[i] = nullptr;
  PJRT_ExecuteOptions opts{}; opts.struct_size = PJRT_STRUCT_SIZE(PJRT_ExecuteOptions, launch_id);
  PJRT_Buffer* const* arg_l = in_s.ptr; PJRT_Buffer** out_l = out_s.ptr; PJRT_Event* ev = nullptr;
  PJRT_LoadedExecutable_Execute_Args ea{sizeof(ea), nullptr, exec_handle->raw, &opts, &arg_l, 1, n_in, &out_l, &ev, h->dev0};
  IdrisTpuStatus st = consumeErr(h->api, h->api->PJRT_LoadedExecutable_Execute(&ea));
  if (st == IDRIS_TPU_OK) st = awaitEvent(h->api, ev);
  if (st != IDRIS_TPU_OK) {
    for (size_t i = 0; i < n_out; ++i) pjrtDestroy<PJRT_Buffer_Destroy_Args>(h->api, h->api->PJRT_Buffer_Destroy, out_s.ptr[i]);
    return st;
  }
  for (size_t i = 0; i < n_out; ++i) {
    out_bufs[i] = new (std::nothrow) IdrisTpuBuffer{h, out_s.ptr[i]};
    if (!out_bufs[i]) {
      for (size_t j = 0; j < i; ++j) { idris_tpu_buffer_free(out_bufs[j]); out_bufs[j] = nullptr; }
      for (size_t j = i; j < n_out; ++j) pjrtDestroy<PJRT_Buffer_Destroy_Args>(h->api, h->api->PJRT_Buffer_Destroy, out_s.ptr[j]);
      return setErr(IDRIS_TPU_ERR_OOM, "out of memory");
    }
  }
  return IDRIS_TPU_OK;
}

IdrisTpuStatus idris_tpu_last_status(void) { return g_status; }
const char* idris_tpu_last_error(void) { return g_err; }
size_t idris_tpu_device_count(const IdrisTpuHandle* handle) { return handle ? handle->num_devs : 0; }

}  // extern "C"
