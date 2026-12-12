// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#include "Tpu/Pjrt.h"

#include <cassert>
#include <cstdio>
#include <cstring>
#include <dlfcn.h>
#include <new>

namespace {

static_assert(sizeof(void*) == 8 &&
              offsetof(PJRT_Api, PJRT_Error_Destroy) == 40 &&
              offsetof(PJRT_Api, PJRT_Error_Message) == 40 + 1 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Error_GetCode) == 40 + 2 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Plugin_Initialize) == 40 + 3 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Event_Destroy) == 40 + 5 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Event_Await) == 40 + 8 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Client_Create) == 40 + 10 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Client_Destroy) == 40 + 11 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Client_PlatformName) == 40 + 12 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Client_PlatformVersion) == 40 + 14 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Client_AddressableDevices) == 40 + 16 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Client_Compile) == 40 + 20 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Client_BufferFromHostBuffer) == 40 + 22 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_DeviceDescription_Id) == 40 + 23 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_DeviceDescription_Kind) == 40 + 26 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Device_GetDescription) == 40 + 29 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Device_LocalHardwareId) == 40 + 31 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_LoadedExecutable_Destroy) == 40 + 50 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_LoadedExecutable_Execute) == 40 + 55 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Buffer_Destroy) == 40 + 58 * sizeof(void*) &&
              offsetof(PJRT_Api, PJRT_Buffer_ToHostBuffer) == 40 + 70 * sizeof(void*));

thread_local IdrisTpuStatus g_status = IDRIS_TPU_OK;
thread_local int32_t g_pjrt_code = static_cast<int32_t>(PJRT_Error_Code_OK);
thread_local char g_err[768] = "";

void copyBounded(char* dst, size_t dst_cap, const char* src, size_t src_len) noexcept {
  assert(dst && dst_cap > 0);
  if (!src || src_len == 0) {
    dst[0] = '\0';
    return;
  }
  const size_t n = src_len < (dst_cap - 1) ? src_len : (dst_cap - 1);
  std::memcpy(dst, src, n);
  dst[n] = '\0';
}

void copyCString(char* dst, size_t dst_cap, const char* src) noexcept {
  copyBounded(dst, dst_cap, src, src ? std::strlen(src) : 0);
}

IdrisTpuStatus setErr(IdrisTpuStatus st, const char* msg) noexcept {
  g_status = st;
  g_pjrt_code = static_cast<int32_t>(PJRT_Error_Code_OK);
  copyCString(g_err, sizeof(g_err), msg ? msg : "");
  return st;
}

void clearErr() noexcept {
  g_status = IDRIS_TPU_OK;
  g_pjrt_code = static_cast<int32_t>(PJRT_Error_Code_OK);
  g_err[0] = '\0';
}

const char* pjrtErrorCodeName(PJRT_Error_Code code) noexcept {
  switch (code) {
    case PJRT_Error_Code_OK: return "OK";
    case PJRT_Error_Code_CANCELLED: return "CANCELLED";
    case PJRT_Error_Code_UNKNOWN: return "UNKNOWN";
    case PJRT_Error_Code_INVALID_ARGUMENT: return "INVALID_ARGUMENT";
    case PJRT_Error_Code_DEADLINE_EXCEEDED: return "DEADLINE_EXCEEDED";
    case PJRT_Error_Code_NOT_FOUND: return "NOT_FOUND";
    case PJRT_Error_Code_ALREADY_EXISTS: return "ALREADY_EXISTS";
    case PJRT_Error_Code_PERMISSION_DENIED: return "PERMISSION_DENIED";
    case PJRT_Error_Code_RESOURCE_EXHAUSTED: return "RESOURCE_EXHAUSTED";
    case PJRT_Error_Code_FAILED_PRECONDITION: return "FAILED_PRECONDITION";
    case PJRT_Error_Code_ABORTED: return "ABORTED";
    case PJRT_Error_Code_OUT_OF_RANGE: return "OUT_OF_RANGE";
    case PJRT_Error_Code_UNIMPLEMENTED: return "UNIMPLEMENTED";
    case PJRT_Error_Code_INTERNAL: return "INTERNAL";
    case PJRT_Error_Code_UNAVAILABLE: return "UNAVAILABLE";
    case PJRT_Error_Code_DATA_LOSS: return "DATA_LOSS";
    case PJRT_Error_Code_UNAUTHENTICATED: return "UNAUTHENTICATED";
  }
  return "UNKNOWN";
}

const char* programFormatLabel(IdrisTpuProgramFormat fmt) noexcept {
  switch (fmt) {
    case IDRIS_TPU_PROGRAM_MLIR: return "mlir";
    case IDRIS_TPU_PROGRAM_VHLO: return "vhlo";
  }
  return "";
}

bool isValidProgramFormat(IdrisTpuProgramFormat fmt) noexcept {
  return fmt == IDRIS_TPU_PROGRAM_MLIR || fmt == IDRIS_TPU_PROGRAM_VHLO;
}

bool isValidBufferType(IdrisTpuDType dtype) noexcept {
  const int v = static_cast<int>(dtype);
  return v >= static_cast<int>(PJRT_Buffer_Type_PRED) &&
         v <= static_cast<int>(PJRT_Buffer_Type_F4E2M1FN) &&
         dtype != PJRT_Buffer_Type_TOKEN;
}

bool isAsciiTpuPlatform(const char* name) noexcept {
  if (!name) return false;
  auto lower = [](char c) noexcept -> char {
    return (c >= 'A' && c <= 'Z') ? static_cast<char>(c - 'A' + 'a') : c;
  };
  return lower(name[0]) == 't' && lower(name[1]) == 'p' && lower(name[2]) == 'u' && name[3] == '\0';
}

// RAII owner for every non-null PJRT_Error*. Guarantees PJRT_Error_Destroy runs
// on every normal and early-return path (zero error-handle leaks).
class PjrtErrorGuard {
 public:
  PjrtErrorGuard(const PJRT_Api* api, PJRT_Error* err) noexcept : api_(api), err_(err) {}
  PjrtErrorGuard(const PjrtErrorGuard&) = delete;
  PjrtErrorGuard& operator=(const PjrtErrorGuard&) = delete;
  ~PjrtErrorGuard() { reset(); }

  explicit operator bool() const noexcept { return err_ != nullptr; }

  void reset() noexcept {
    if (!err_) return;
    assert(api_ && api_->PJRT_Error_Destroy);
    PJRT_Error_Destroy_Args a{sizeof(a), nullptr, err_};
    api_->PJRT_Error_Destroy(&a);
    err_ = nullptr;
  }

  IdrisTpuStatus consume(const char* context) noexcept {
    if (!err_) return IDRIS_TPU_OK;
    assert(api_ && api_->PJRT_Error_Destroy);
    PJRT_Error_Code code = PJRT_Error_Code_UNKNOWN;
    if (api_->PJRT_Error_GetCode) {
      PJRT_Error_GetCode_Args ca{
          PJRT_STRUCT_SIZE(PJRT_Error_GetCode_Args, code), nullptr, err_, PJRT_Error_Code_UNKNOWN};
      PjrtErrorGuard code_err(api_, api_->PJRT_Error_GetCode(&ca));
      if (!code_err) code = ca.code;
    }
    char msg_buf[512] = "";
    if (api_->PJRT_Error_Message) {
      PJRT_Error_Message_Args ma{sizeof(ma), nullptr, err_, nullptr, 0};
      api_->PJRT_Error_Message(&ma);
      copyBounded(msg_buf, sizeof(msg_buf), ma.message, ma.message_size);
    } else {
      copyCString(msg_buf, sizeof(msg_buf), "PJRT call failed");
    }
    g_status = IDRIS_TPU_ERR_PJRT;
    g_pjrt_code = static_cast<int32_t>(code);
    if (context && context[0]) {
      std::snprintf(g_err, sizeof(g_err), "%s [PJRT %s(%d)]: %s",
                    context, pjrtErrorCodeName(code), static_cast<int>(code),
                    msg_buf[0] ? msg_buf : "no error message");
    } else {
      std::snprintf(g_err, sizeof(g_err), "[PJRT %s(%d)]: %s",
                    pjrtErrorCodeName(code), static_cast<int>(code),
                    msg_buf[0] ? msg_buf : "no error message");
    }
    reset();
    return IDRIS_TPU_ERR_PJRT;
  }

 private:
  const PJRT_Api* api_;
  PJRT_Error* err_;
};

class DlGuard {
 public:
  explicit DlGuard(void* dl) noexcept : dl_(dl) {}
  DlGuard(const DlGuard&) = delete;
  DlGuard& operator=(const DlGuard&) = delete;
  ~DlGuard() { if (dl_) dlclose(dl_); }

  void* get() const noexcept { return dl_; }
  void* release() noexcept {
    void* out = dl_;
    dl_ = nullptr;
    return out;
  }

 private:
  void* dl_;
};

template <class Ptr, class DestroyArgs, PJRT_Error* (*PJRT_Api::*DestroyMember)(DestroyArgs*)>
class PjrtObjGuard {
 public:
  PjrtObjGuard(const PJRT_Api* api, Ptr* ptr) noexcept : api_(api), ptr_(ptr) {}
  PjrtObjGuard(const PjrtObjGuard&) = delete;
  PjrtObjGuard& operator=(const PjrtObjGuard&) = delete;
  ~PjrtObjGuard() { reset(); }

  Ptr* get() const noexcept { return ptr_; }
  Ptr** slot() noexcept { return &ptr_; }
  explicit operator bool() const noexcept { return ptr_ != nullptr; }

  Ptr* release() noexcept {
    Ptr* out = ptr_;
    ptr_ = nullptr;
    return out;
  }

  IdrisTpuStatus destroyChecked(const char* context) noexcept {
    if (!ptr_) return IDRIS_TPU_OK;
    assert(api_ && (api_->*DestroyMember));
    DestroyArgs da{sizeof(da), nullptr, ptr_};
    ptr_ = nullptr;
    PjrtErrorGuard err(api_, (api_->*DestroyMember)(&da));
    return err.consume(context);
  }

  void reset() noexcept {
    if (!ptr_) return;
    assert(api_ && (api_->*DestroyMember));
    DestroyArgs da{sizeof(da), nullptr, ptr_};
    ptr_ = nullptr;
    PjrtErrorGuard err(api_, (api_->*DestroyMember)(&da));
    err.reset();
  }

 private:
  const PJRT_Api* api_;
  Ptr* ptr_;
};

using PjrtClientGuard = PjrtObjGuard<PJRT_Client, PJRT_Client_Destroy_Args, &PJRT_Api::PJRT_Client_Destroy>;
using PjrtExecutableGuard =
    PjrtObjGuard<PJRT_LoadedExecutable, PJRT_LoadedExecutable_Destroy_Args, &PJRT_Api::PJRT_LoadedExecutable_Destroy>;
using PjrtBufferGuard = PjrtObjGuard<PJRT_Buffer, PJRT_Buffer_Destroy_Args, &PJRT_Api::PJRT_Buffer_Destroy>;
using PjrtEventGuard = PjrtObjGuard<PJRT_Event, PJRT_Event_Destroy_Args, &PJRT_Api::PJRT_Event_Destroy>;

IdrisTpuStatus awaitAndDestroyEvent(const PJRT_Api* api, PjrtEventGuard& ev, const char* context) noexcept {
  if (!ev) return IDRIS_TPU_OK;
  assert(api && api->PJRT_Event_Await);
  PJRT_Event_Await_Args aa{sizeof(aa), nullptr, ev.get()};
  PjrtErrorGuard await_err(api, api->PJRT_Event_Await(&aa));
  IdrisTpuStatus st = await_err.consume(context);
  if (st == IDRIS_TPU_OK) {
    st = ev.destroyChecked("PJRT_Event_Destroy");
  } else {
    ev.reset();
  }
  return st;
}

bool apiComplete(const PJRT_Api* a) noexcept {
  // Only minor revisions guarantee that new slots follow this table prefix.
  return a && a->struct_size >= sizeof(PJRT_Api) && a->pjrt_api_version.major_version == 0 &&
         a->PJRT_Error_Destroy &&
         a->PJRT_Event_Destroy && a->PJRT_Event_Await && a->PJRT_Client_Create &&
         a->PJRT_Client_Destroy && a->PJRT_Client_AddressableDevices && a->PJRT_Client_Compile &&
         a->PJRT_Client_BufferFromHostBuffer && a->PJRT_LoadedExecutable_Destroy &&
         a->PJRT_LoadedExecutable_Execute && a->PJRT_Buffer_Destroy && a->PJRT_Buffer_ToHostBuffer;
}

// Non-owning input scratch buffer array (stack-backed up to 64 elements).
struct BufRefScratch {
  PJRT_Buffer* stk[64];
  PJRT_Buffer** ptr = nullptr;
  size_t n = 0;

  bool alloc(size_t c) noexcept {
    n = c;
    ptr = c <= 64 ? stk : new (std::nothrow) PJRT_Buffer*[c];
    return ptr != nullptr;
  }

  ~BufRefScratch() {
    if (n > 64) delete[] ptr;
  }
};

// Owning output buffer array: destroys every non-null PJRT_Buffer* still owned
// on scope exit (eliminating leaks on execution error or partial OOM).
struct OwnedBufListGuard {
  const PJRT_Api* api = nullptr;
  PJRT_Buffer* stk[64];
  PJRT_Buffer** ptr = nullptr;
  size_t n = 0;

  explicit OwnedBufListGuard(const PJRT_Api* a) noexcept : api(a) {}
  OwnedBufListGuard(const OwnedBufListGuard&) = delete;
  OwnedBufListGuard& operator=(const OwnedBufListGuard&) = delete;

  bool alloc(size_t c) noexcept {
    n = c;
    ptr = c <= 64 ? stk : new (std::nothrow) PJRT_Buffer*[c];
    if (!ptr) return false;
    for (size_t i = 0; i < c; ++i) ptr[i] = nullptr;
    return true;
  }

  PJRT_Buffer* releaseAt(size_t i) noexcept {
    assert(i < n && ptr);
    PJRT_Buffer* out = ptr[i];
    ptr[i] = nullptr;
    return out;
  }

  ~OwnedBufListGuard() {
    if (ptr) {
      for (size_t i = 0; i < n; ++i) {
        if (ptr[i]) {
          PjrtBufferGuard g(api, ptr[i]);
          g.reset();
        }
      }
      if (n > 64) delete[] ptr;
    }
  }
};

void queryPlatformMetadata(const PJRT_Api* api, PJRT_Client* client, IdrisTpuPluginInfo& info) noexcept {
  copyCString(info.platform_name, sizeof(info.platform_name), "unknown");
  copyCString(info.platform_version, sizeof(info.platform_version), "unknown");
  info.is_tpu_platform = 0;
  if (api->PJRT_Client_PlatformName) {
    PJRT_Client_PlatformName_Args pa{sizeof(pa), nullptr, client, nullptr, 0};
    PjrtErrorGuard err(api, api->PJRT_Client_PlatformName(&pa));
    if (!err && pa.platform_name && pa.platform_name_size > 0) {
      copyBounded(info.platform_name, sizeof(info.platform_name), pa.platform_name, pa.platform_name_size);
      info.is_tpu_platform = isAsciiTpuPlatform(info.platform_name) ? 1 : 0;
    }
  }
  if (api->PJRT_Client_PlatformVersion) {
    PJRT_Client_PlatformVersion_Args va{sizeof(va), nullptr, client, nullptr, 0};
    PjrtErrorGuard err(api, api->PJRT_Client_PlatformVersion(&va));
    if (!err && va.platform_version && va.platform_version_size > 0) {
      copyBounded(info.platform_version, sizeof(info.platform_version), va.platform_version, va.platform_version_size);
    }
  }
}

void querySelectedDeviceMetadata(
    const PJRT_Api* api, PJRT_Device* dev, size_t dev_index, IdrisTpuPluginInfo& info) noexcept {
  info.selected_device_index = dev_index;
  info.selected_device_id = -1;
  info.selected_local_hardware_id = -1;
  copyCString(info.selected_device_kind, sizeof(info.selected_device_kind), "unknown");
  if (!dev) return;

  if (api->PJRT_Device_LocalHardwareId) {
    PJRT_Device_LocalHardwareId_Args la{
        PJRT_STRUCT_SIZE(PJRT_Device_LocalHardwareId_Args, local_hardware_id), nullptr, dev, -1};
    PjrtErrorGuard err(api, api->PJRT_Device_LocalHardwareId(&la));
    if (!err) info.selected_local_hardware_id = static_cast<int32_t>(la.local_hardware_id);
  }
  if (api->PJRT_Device_GetDescription) {
    PJRT_Device_GetDescription_Args ga{sizeof(ga), nullptr, dev, nullptr};
    PjrtErrorGuard gerr(api, api->PJRT_Device_GetDescription(&ga));
    if (!gerr && ga.device_description) {
      if (api->PJRT_DeviceDescription_Id) {
        PJRT_DeviceDescription_Id_Args ia{
            PJRT_STRUCT_SIZE(PJRT_DeviceDescription_Id_Args, id), nullptr, ga.device_description, -1};
        PjrtErrorGuard ierr(api, api->PJRT_DeviceDescription_Id(&ia));
        if (!ierr) info.selected_device_id = static_cast<int32_t>(ia.id);
      }
      if (api->PJRT_DeviceDescription_Kind) {
        PJRT_DeviceDescription_Kind_Args ka{sizeof(ka), nullptr, ga.device_description, nullptr, 0};
        PjrtErrorGuard kerr(api, api->PJRT_DeviceDescription_Kind(&ka));
        if (!kerr && ka.device_kind && ka.device_kind_size > 0) {
          copyBounded(info.selected_device_kind, sizeof(info.selected_device_kind),
                      ka.device_kind, ka.device_kind_size);
        }
      }
    }
  }
}

bool hasMlirBytecodeMagic(const char* code, size_t len) noexcept {
  return code && len >= 4 &&
         static_cast<unsigned char>(code[0]) == static_cast<unsigned char>('M') &&
         static_cast<unsigned char>(code[1]) == static_cast<unsigned char>('L') &&
         static_cast<unsigned char>(code[2]) == 0xEFU &&
         static_cast<unsigned char>(code[3]) == static_cast<unsigned char>('R');
}

}  // namespace

struct IdrisTpuHandle {
  void* dl;
  const PJRT_Api* api;
  PJRT_Client* client;
  PJRT_Device* const* devices;
  size_t num_devs;
  size_t selected_dev_idx;
  PJRT_Device* selected_dev;
  IdrisTpuPluginInfo info;
};

struct IdrisTpuExecutable {
  IdrisTpuHandle* owner;
  PJRT_LoadedExecutable* raw;
  IdrisTpuProgramFormat format;
};

struct IdrisTpuBuffer {
  IdrisTpuHandle* owner;
  PJRT_Device* device;
  PJRT_Buffer* raw;
};

extern "C" {

IdrisTpuHandle* idris_tpu_init_device(const char* libtpu_path, size_t device_index) {
  clearErr();
  const char* resolved_path = (libtpu_path && libtpu_path[0]) ? libtpu_path : "libtpu.so";
  DlGuard dl(dlopen(resolved_path, RTLD_NOW | RTLD_LOCAL));
  if (!dl.get()) {
    setErr(IDRIS_TPU_ERR_DLOPEN, dlerror());
    return nullptr;
  }

  auto get_api = reinterpret_cast<PJRT_GetApiFn>(dlsym(dl.get(), "GetPjrtApi"));
  if (!get_api) {
    setErr(IDRIS_TPU_ERR_MISSING_SYM, "missing GetPjrtApi symbol in PJRT plugin");
    return nullptr;
  }

  const PJRT_Api* api = get_api();
  if (!apiComplete(api)) {
    setErr(IDRIS_TPU_ERR_ABI_INCOMPAT, "incomplete or ABI-incompatible PJRT_Api table");
    return nullptr;
  }

  if (api->PJRT_Plugin_Initialize) {
    PJRT_Plugin_Initialize_Args pa{sizeof(pa), nullptr};
    PjrtErrorGuard init_err(api, api->PJRT_Plugin_Initialize(&pa));
    if (init_err.consume("PJRT_Plugin_Initialize") != IDRIS_TPU_OK) return nullptr;
  }

  PJRT_Client_Create_Args ca{};
  ca.struct_size = PJRT_STRUCT_SIZE(PJRT_Client_Create_Args, client);
  PjrtErrorGuard create_err(api, api->PJRT_Client_Create(&ca));
  PjrtClientGuard client(api, ca.client);
  if (create_err.consume("PJRT_Client_Create") != IDRIS_TPU_OK) return nullptr;
  if (!client) {
    setErr(IDRIS_TPU_ERR_PJRT, "PJRT_Client_Create succeeded with null client");
    return nullptr;
  }

  PJRT_Client_AddressableDevices_Args da{sizeof(da), nullptr, client.get(), nullptr, 0};
  PjrtErrorGuard dev_err(api, api->PJRT_Client_AddressableDevices(&da));
  if (dev_err.consume("PJRT_Client_AddressableDevices") != IDRIS_TPU_OK) return nullptr;
  if (da.num_addressable_devices == 0 || !da.addressable_devices) {
    setErr(IDRIS_TPU_ERR_NO_DEVICE, "PJRT plugin reported zero addressable devices");
    return nullptr;
  }
  if (device_index >= da.num_addressable_devices || !da.addressable_devices[device_index]) {
    char msg[160];
    std::snprintf(msg, sizeof(msg),
                  "requested PJRT device index %zu out of range (addressable_device_count=%zu)",
                  device_index, da.num_addressable_devices);
    setErr(IDRIS_TPU_ERR_NO_DEVICE, msg);
    return nullptr;
  }

  IdrisTpuPluginInfo info{};
  copyCString(info.library_path, sizeof(info.library_path), resolved_path);
  info.api_major_version = static_cast<int32_t>(api->pjrt_api_version.major_version);
  info.api_minor_version = static_cast<int32_t>(api->pjrt_api_version.minor_version);
  info.addressable_device_count = da.num_addressable_devices;
  queryPlatformMetadata(api, client.get(), info);
  querySelectedDeviceMetadata(api, da.addressable_devices[device_index], device_index, info);

  auto* h = new (std::nothrow) IdrisTpuHandle{
      dl.get(), api, client.get(), da.addressable_devices,
      da.num_addressable_devices, device_index, da.addressable_devices[device_index], info};
  if (!h) {
    setErr(IDRIS_TPU_ERR_OOM, "out of memory allocating IdrisTpuHandle");
    return nullptr;
  }
  client.release();
  dl.release();
  return h;
}

IdrisTpuHandle* idris_tpu_init(const char* libtpu_path) {
  return idris_tpu_init_device(libtpu_path, 0);
}

IdrisTpuStatus idris_tpu_select_device(IdrisTpuHandle* handle, size_t device_index) {
  clearErr();
  if (!handle || !handle->devices) {
    return setErr(IDRIS_TPU_ERR_INVALID_ARG, "null IdrisTpuHandle in idris_tpu_select_device");
  }
  if (device_index >= handle->num_devs || !handle->devices[device_index]) {
    char msg[160];
    std::snprintf(msg, sizeof(msg),
                  "requested PJRT device index %zu out of range (addressable_device_count=%zu)",
                  device_index, handle->num_devs);
    return setErr(IDRIS_TPU_ERR_NO_DEVICE, msg);
  }
  handle->selected_dev_idx = device_index;
  handle->selected_dev = handle->devices[device_index];
  querySelectedDeviceMetadata(handle->api, handle->selected_dev, device_index, handle->info);
  return IDRIS_TPU_OK;
}

IdrisTpuStatus idris_tpu_plugin_info(const IdrisTpuHandle* handle, IdrisTpuPluginInfo* out_info) {
  clearErr();
  if (!handle || !out_info) {
    return setErr(IDRIS_TPU_ERR_INVALID_ARG, "invalid arguments to idris_tpu_plugin_info");
  }
  *out_info = handle->info;
  return IDRIS_TPU_OK;
}

void idris_tpu_shutdown(IdrisTpuHandle* handle) {
  if (!handle) return;
  PjrtClientGuard client(handle->api, handle->client);
  DlGuard dl(handle->dl);
  client.reset();
  delete handle;
}

IdrisTpuExecutable* idris_tpu_compile_program(
    IdrisTpuHandle* handle, const char* code, size_t code_len, IdrisTpuProgramFormat format) {
  clearErr();
  if (!handle || !code || code_len == 0 || !isValidProgramFormat(format)) {
    setErr(IDRIS_TPU_ERR_INVALID_ARG, "invalid compile arguments or unknown program format");
    return nullptr;
  }
  if (format == IDRIS_TPU_PROGRAM_VHLO && !hasMlirBytecodeMagic(code, code_len)) {
    setErr(IDRIS_TPU_ERR_INVALID_ARG,
           "IDRIS_TPU_PROGRAM_VHLO requires MLIR bytecode header (ML\\xefR); refusing plain text as vhlo");
    return nullptr;
  }

  // OpenXLA PJRT uses format string "mlir" for both MLIR text and VHLO bytecode;
  // IdrisTpuExecutable records the explicit format enum ("mlir" vs "vhlo") separately.
  PJRT_Program prog{sizeof(prog), nullptr, const_cast<char*>(code), code_len, "mlir", 4};
  PJRT_Client_Compile_Args ca{sizeof(ca), nullptr, handle->client, &prog, nullptr, 0, nullptr};

  char ctx[192];
  std::snprintf(ctx, sizeof(ctx), "PJRT_Client_Compile(format=%s, platform=%s, device_idx=%zu)",
                programFormatLabel(format), handle->info.platform_name, handle->selected_dev_idx);

  PjrtErrorGuard err(handle->api, handle->api->PJRT_Client_Compile(&ca));
  PjrtExecutableGuard exec(handle->api, ca.executable);
  if (err.consume(ctx) != IDRIS_TPU_OK) return nullptr;
  if (!exec) {
    char msg[240];
    std::snprintf(msg, sizeof(msg), "%s returned null executable without PJRT_Error", ctx);
    setErr(IDRIS_TPU_ERR_PJRT, msg);
    return nullptr;
  }

  auto* ex = new (std::nothrow) IdrisTpuExecutable{handle, exec.get(), format};
  if (!ex) {
    setErr(IDRIS_TPU_ERR_OOM, "out of memory allocating IdrisTpuExecutable");
    return nullptr;
  }
  exec.release();
  return ex;
}

IdrisTpuExecutable* idris_tpu_compile_stablehlo(IdrisTpuHandle* handle, const char* mlir_text, size_t mlir_len) {
  return idris_tpu_compile_program(handle, mlir_text, mlir_len, IDRIS_TPU_PROGRAM_MLIR);
}

const char* idris_tpu_executable_format(const IdrisTpuExecutable* exec_handle) {
  return exec_handle ? programFormatLabel(exec_handle->format) : "";
}

IdrisTpuProgramFormat idris_tpu_executable_format_kind(const IdrisTpuExecutable* exec_handle) {
  return exec_handle ? exec_handle->format : IDRIS_TPU_PROGRAM_MLIR;
}

void idris_tpu_executable_free(IdrisTpuExecutable* exec_handle) {
  if (!exec_handle) return;
  PjrtExecutableGuard exec(exec_handle->owner->api, exec_handle->raw);
  exec.reset();
  delete exec_handle;
}

IdrisTpuBuffer* idris_tpu_hbm_upload(
    IdrisTpuHandle* handle, const void* host_data, IdrisTpuDType dtype, const int64_t* dims, size_t num_dims) {
  clearErr();
  if (!handle || !host_data || (num_dims > 0 && !dims) || !isValidBufferType(dtype)) {
    setErr(IDRIS_TPU_ERR_INVALID_ARG, "invalid HBM upload arguments or unsupported dtype");
    return nullptr;
  }
  for (size_t i = 0; i < num_dims; ++i) {
    if (dims[i] < 0) {
      setErr(IDRIS_TPU_ERR_INVALID_ARG, "negative tensor dimension in idris_tpu_hbm_upload");
      return nullptr;
    }
  }

  PJRT_Client_BufferFromHostBuffer_Args ba{};
  ba.struct_size = PJRT_STRUCT_SIZE(PJRT_Client_BufferFromHostBuffer_Args, buffer);
  ba.client = handle->client;
  ba.data = host_data;
  ba.type = dtype;
  ba.dims = dims;
  ba.num_dims = num_dims;
  ba.host_buffer_semantics = PJRT_HostBufferSemantics_kImmutableUntilTransferCompletes;
  ba.device = handle->selected_dev;

  PjrtErrorGuard call_err(handle->api, handle->api->PJRT_Client_BufferFromHostBuffer(&ba));
  PjrtEventGuard done_ev(handle->api, ba.done_with_host_buffer);
  PjrtBufferGuard buf(handle->api, ba.buffer);
  if (call_err.consume("PJRT_Client_BufferFromHostBuffer") != IDRIS_TPU_OK) return nullptr;
  if (awaitAndDestroyEvent(handle->api, done_ev, "PJRT_Event_Await(upload)") != IDRIS_TPU_OK) return nullptr;
  if (!buf) {
    setErr(IDRIS_TPU_ERR_PJRT, "PJRT_Client_BufferFromHostBuffer returned null buffer");
    return nullptr;
  }

  auto* out = new (std::nothrow) IdrisTpuBuffer{handle, handle->selected_dev, buf.get()};
  if (!out) {
    setErr(IDRIS_TPU_ERR_OOM, "out of memory allocating IdrisTpuBuffer");
    return nullptr;
  }
  buf.release();
  return out;
}

IdrisTpuStatus idris_tpu_hbm_download(IdrisTpuBuffer* buf, void* host_dst, size_t dst_bytes) {
  clearErr();
  if (!buf || !buf->owner || !buf->raw || !host_dst || dst_bytes == 0) {
    return setErr(IDRIS_TPU_ERR_INVALID_ARG, "invalid HBM download arguments");
  }
  PJRT_Buffer_ToHostBuffer_Args ta{sizeof(ta), nullptr, buf->raw, nullptr, host_dst, dst_bytes, nullptr};
  PjrtErrorGuard call_err(buf->owner->api, buf->owner->api->PJRT_Buffer_ToHostBuffer(&ta));
  PjrtEventGuard ev(buf->owner->api, ta.event);
  if (call_err.consume("PJRT_Buffer_ToHostBuffer") != IDRIS_TPU_OK) return g_status;
  return awaitAndDestroyEvent(buf->owner->api, ev, "PJRT_Event_Await(download)");
}

void idris_tpu_buffer_free(IdrisTpuBuffer* buf) {
  if (!buf) return;
  PjrtBufferGuard raw(buf->owner->api, buf->raw);
  raw.reset();
  delete buf;
}

IdrisTpuStatus idris_tpu_execute(
    IdrisTpuExecutable* exec_handle, IdrisTpuBuffer* const* in_bufs, size_t n_in,
    IdrisTpuBuffer** out_bufs, size_t n_out) {
  clearErr();
  if (!exec_handle || !exec_handle->owner || !exec_handle->raw ||
      (n_in > 0 && !in_bufs) || (n_out > 0 && !out_bufs)) {
    return setErr(IDRIS_TPU_ERR_INVALID_ARG, "invalid execute arguments");
  }
  IdrisTpuHandle* h = exec_handle->owner;
  BufRefScratch in_s;
  OwnedBufListGuard out_s(h->api);
  if (!in_s.alloc(n_in) || !out_s.alloc(n_out)) {
    return setErr(IDRIS_TPU_ERR_OOM, "out of memory allocating execute buffer lists");
  }
  for (size_t i = 0; i < n_in; ++i) {
    if (!in_bufs[i] || in_bufs[i]->owner != h || !in_bufs[i]->raw) {
      return setErr(IDRIS_TPU_ERR_INVALID_ARG, "null or foreign input buffer in idris_tpu_execute");
    }
    if (in_bufs[i]->device != h->selected_dev) {
      return setErr(IDRIS_TPU_ERR_INVALID_ARG, "input buffer resides on a different PJRT device than selected_dev");
    }
    in_s.ptr[i] = in_bufs[i]->raw;
  }

  PJRT_ExecuteOptions opts{};
  opts.struct_size = PJRT_STRUCT_SIZE(PJRT_ExecuteOptions, launch_id);
  PJRT_Buffer* const* arg_l = in_s.ptr;
  PJRT_Buffer** out_l = out_s.ptr;
  PJRT_Event* raw_ev = nullptr;
  PJRT_LoadedExecutable_Execute_Args ea{
      sizeof(ea), nullptr, exec_handle->raw, &opts, &arg_l, 1, n_in, &out_l, &raw_ev, h->selected_dev};

  PjrtErrorGuard exec_err(h->api, h->api->PJRT_LoadedExecutable_Execute(&ea));
  PjrtEventGuard ev(h->api, raw_ev);
  if (exec_err.consume("PJRT_LoadedExecutable_Execute") != IDRIS_TPU_OK) return g_status;
  if (awaitAndDestroyEvent(h->api, ev, "PJRT_Event_Await(execute)") != IDRIS_TPU_OK) return g_status;

  for (size_t i = 0; i < n_out; ++i) {
    if (!out_s.ptr[i]) {
      for (size_t j = 0; j < i; ++j) {
        idris_tpu_buffer_free(out_bufs[j]);
        out_bufs[j] = nullptr;
      }
      return setErr(IDRIS_TPU_ERR_PJRT, "PJRT_LoadedExecutable_Execute produced null output buffer");
    }
    out_bufs[i] = new (std::nothrow) IdrisTpuBuffer{h, h->selected_dev, out_s.ptr[i]};
    if (!out_bufs[i]) {
      for (size_t j = 0; j < i; ++j) {
        idris_tpu_buffer_free(out_bufs[j]);
        out_bufs[j] = nullptr;
      }
      return setErr(IDRIS_TPU_ERR_OOM, "out of memory wrapping output IdrisTpuBuffer");
    }
    out_s.releaseAt(i);
  }
  return IDRIS_TPU_OK;
}

IdrisTpuStatus idris_tpu_last_status(void) { return g_status; }
int32_t idris_tpu_last_pjrt_error_code(void) { return g_pjrt_code; }
const char* idris_tpu_last_error(void) { return g_err; }
size_t idris_tpu_device_count(const IdrisTpuHandle* handle) { return handle ? handle->num_devs : 0; }

}  // extern "C"
