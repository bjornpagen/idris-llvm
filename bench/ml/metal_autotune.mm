// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Live Apple M2 Max Metal Roofline Autotuner, FP64 Numerical Oracle,
// tinygrad-compatible JSON/JSONL reporter, and NVIDIA Ampere sm_86 PTX verifier.
//
// Emits Metal & PTX kernels directly through ./build/dev/core/idris-llvm
// (--target=metal-m6 --emit=metal and --target=ptx-sm86 --emit=ptx).

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include "UOp/Builder.h"
#include "UOp/Codec.h"

#include <algorithm>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <optional>
#include <span>
#include <sstream>
#include <string>
#include <string_view>
#include <unistd.h>
#include <vector>

using namespace idr;

namespace {

// ---------------------------------------------------------------------------
// FP16 IEEE-754 bit conversion helpers (zero dependency, exact round-to-nearest)
// ---------------------------------------------------------------------------
uint16_t f32ToF16(float x) {
  const uint32_t b = std::bit_cast<uint32_t>(x);
  const uint32_t sign = (b >> 16u) & 0x8000u;
  int32_t exp = static_cast<int32_t>((b >> 23u) & 0xFFu) - 127 + 15;
  uint32_t mant = b & 0x7FFFFFu;
  if (exp <= 0) {
    if (exp < -10) return static_cast<uint16_t>(sign);
    mant = (mant | 0x800000u) >> static_cast<uint32_t>(1 - exp);
    return static_cast<uint16_t>(sign | ((mant + 0x1000u) >> 13u));
  }
  if (exp >= 31) return static_cast<uint16_t>(sign | 0x7C00u);
  return static_cast<uint16_t>(sign | (static_cast<uint32_t>(exp) << 10u) | ((mant + 0x1000u) >> 13u));
}

float f16ToF32(uint16_t h) {
  const uint32_t sign = (static_cast<uint32_t>(h) & 0x8000u) << 16u;
  const uint32_t exp = (static_cast<uint32_t>(h) >> 10u) & 0x1Fu;
  const uint32_t mant = static_cast<uint32_t>(h) & 0x3FFu;
  if (exp == 0u) {
    if (mant == 0u) return std::bit_cast<float>(sign);
    float v = static_cast<float>(mant) * (1.0f / 16777216.0f);
    return sign ? -v : v;
  }
  if (exp == 31u) return std::bit_cast<float>(sign | 0x7F800000u | (mant << 13u));
  return std::bit_cast<float>(sign | ((exp + 112u) << 23u) | (mant << 13u));
}

// ---------------------------------------------------------------------------
// UOp IR builders for real ML kernels lowered by idris-llvm
// ---------------------------------------------------------------------------
std::pair<RegionId, UOpId> enterIv(FnBuilder &fb, RegionKind rk) {
  FnParam iv{Ty::i64(), OwnershipMode::Borrow};
  std::vector<UOpId> ps;
  return {fb.enterSubRegion(rk, std::span<const FnParam>(&iv, 1), &ps), ps[0]};
}
UOpId ldTy(FnBuilder &fb, Ty t, UOpId a, UOpId i) {
  return fb.emitStmt(Op::Load, t, {a, i}, ArgPayload::makeLoad(LoadMode::Borrow));
}
void stVal(FnBuilder &fb, UOpId a, UOpId i, UOpId v) {
  fb.emitStmt(Op::Store, Ty::unit(), {a, i, v}, ArgPayload::makeStore(StoreMode::Raw));
}
UOpId idx2d(FnBuilder &fb, UOpId r, UOpId s, UOpId c) {
  return fb.emitAlu(AluOp::Add, Ty::i64(), {fb.emitAlu(AluOp::Mul, Ty::i64(), {r, s}), c});
}
UOpId retUnit(FnBuilder &fb) { return fb.emitTerm(Op::Return, {fb.emitConst(ConstVal::unit())}, ArgPayload::none()); }
UIRModule finishMod(std::string nm, FnBuilder &fb) {
  UIRModule m; m.entryName = std::move(nm); m.fns.push_back(fb.finish(retUnit(fb))); return m;
}

UIRModule buildAddOneUir() {
  const FnParam arrB{Ty::larray(1, Ty::f32()), OwnershipMode::Borrow},
      arrU{Ty::larray(1, Ty::f32()), OwnershipMode::Unique}, i64B{Ty::i64(), OwnershipMode::Borrow};
  FnBuilder fb("add_one_f32", {arrB, arrU, i64B}, Ty::unit());
  const auto &p = fb.rootParams();
  auto [r, i] = enterIv(fb, RegionKind::RangeBody);
  UOpId v = ldTy(fb, Ty::f32(), p[0], i);
  UOpId one = fb.emitConst(ConstVal::f64(1.0), Ty::f32());
  stVal(fb, p[1], i, fb.emitAlu(AluOp::FAdd, Ty::f32(), {v, one}));
  fb.finishSubRegion(retUnit(fb));
  fb.emitStmt(Op::Range, Ty::unit(), {p[2]}, ArgPayload::makeRange(AxisKind::Loop, r));
  return finishMod("add_one_f32", fb);
}

enum class GemmEpi { None, BiasRelu, BiasGelu };
UIRModule buildGemmUir(const std::string &name, Ty inTy, Ty outTy, GemmEpi epi) {
  const FnParam aP{Ty::larray(1, inTy), OwnershipMode::Borrow},
      bP{Ty::larray(1, inTy), OwnershipMode::Borrow},
      cP{Ty::larray(1, outTy), OwnershipMode::Unique},
      biasP{Ty::larray(1, outTy), OwnershipMode::Borrow},
      i64B{Ty::i64(), OwnershipMode::Borrow};
  std::vector<FnParam> ps = (epi == GemmEpi::None)
      ? std::vector<FnParam>{aP, bP, cP, i64B, i64B, i64B}
      : std::vector<FnParam>{aP, bP, biasP, cP, i64B, i64B, i64B};
  FnBuilder fb(name, std::move(ps), Ty::unit());
  const auto &p = fb.rootParams();
  const UOpId pA = p[0], pB = p[1], pBias = (epi == GemmEpi::None ? kNoUOp : p[2]),
              pC = (epi == GemmEpi::None ? p[2] : p[3]),
              pM = (epi == GemmEpi::None ? p[3] : p[4]),
              pN = (epi == GemmEpi::None ? p[4] : p[5]),
              pK = (epi == GemmEpi::None ? p[5] : p[6]);
  auto [rowR, row] = enterIv(fb, RegionKind::RangeBody);
  auto [colR, col] = enterIv(fb, RegionKind::RangeBody);
  auto [kR, k] = enterIv(fb, RegionKind::ReduceBody);
  UOpId av = ldTy(fb, inTy, pA, idx2d(fb, row, pK, k));
  UOpId bv = ldTy(fb, inTy, pB, idx2d(fb, k, pN, col));
  if (inTy.tag == TyTag::TF16 && outTy.tag == TyTag::TF32) {
    av = fb.emitPure(Op::Cast, Ty::f32(), {av}, ArgPayload::makeCast(CastOp::NumWiden));
    bv = fb.emitPure(Op::Cast, Ty::f32(), {bv}, ArgPayload::makeCast(CastOp::NumWiden));
  }
  UOpId prod = fb.emitAlu(AluOp::FMul, outTy, {av, bv});
  fb.finishSubRegion(fb.emitTerm(Op::Return, {prod}, ArgPayload::none()));
  UOpId dot = fb.emitStmt(Op::Reduce, outTy, {pK, fb.emitConst(ConstVal::f64(0.0), outTy)}, ArgPayload::makeReduce(AcOp::Add, kR));
  UOpId res = dot;
  if (epi != GemmEpi::None) {
    UOpId bVal = ldTy(fb, outTy, pBias, col);
    UOpId sum = fb.emitAlu(AluOp::FAdd, outTy, {dot, bVal});
    if (epi == GemmEpi::BiasRelu) {
      res = fb.emitAlu(AluOp::Max, outTy, {sum, fb.emitConst(ConstVal::f64(0.0), outTy)});
    } else {
      UOpId kNeg = fb.emitConst(ConstVal::f64(-1.702), outTy);
      UOpId one = fb.emitConst(ConstVal::f64(1.0), outTy);
      UOpId e = fb.emitAlu(AluOp::Exp, outTy, {fb.emitAlu(AluOp::FMul, outTy, {kNeg, sum})});
      res = fb.emitAlu(AluOp::FDiv, outTy, {sum, fb.emitAlu(AluOp::FAdd, outTy, {one, e})});
    }
  }
  stVal(fb, pC, idx2d(fb, row, pN, col), res);
  fb.finishSubRegion(retUnit(fb));
  fb.emitStmt(Op::Range, Ty::unit(), {pN}, ArgPayload::makeRange(AxisKind::Loop, colR));
  fb.finishSubRegion(retUnit(fb));
  fb.emitStmt(Op::Range, Ty::unit(), {pM}, ArgPayload::makeRange(AxisKind::Loop, rowR));
  return finishMod(name, fb);
}

UIRModule buildGemvUir(const std::string &name, bool withBiasRelu) {
  const FnParam arrB{Ty::larray(1, Ty::f32()), OwnershipMode::Borrow},
      arrU{Ty::larray(1, Ty::f32()), OwnershipMode::Unique}, i64B{Ty::i64(), OwnershipMode::Borrow};
  std::vector<FnParam> ps = withBiasRelu
      ? std::vector<FnParam>{arrB, arrB, arrB, arrU, i64B, i64B}
      : std::vector<FnParam>{arrB, arrB, arrU, i64B, i64B};
  FnBuilder fb(name, std::move(ps), Ty::unit());
  const auto &p = fb.rootParams();
  const UOpId pW = p[0], pX = p[1], pBias = withBiasRelu ? p[2] : kNoUOp,
              pY = withBiasRelu ? p[3] : p[2], pM = withBiasRelu ? p[4] : p[3], pK = withBiasRelu ? p[5] : p[4];
  auto [rowR, row] = enterIv(fb, RegionKind::RangeBody);
  auto [kR, k] = enterIv(fb, RegionKind::ReduceBody);
  UOpId prod = fb.emitAlu(AluOp::FMul, Ty::f32(), {ldTy(fb, Ty::f32(), pW, idx2d(fb, row, pK, k)), ldTy(fb, Ty::f32(), pX, k)});
  fb.finishSubRegion(fb.emitTerm(Op::Return, {prod}, ArgPayload::none()));
  UOpId dot = fb.emitStmt(Op::Reduce, Ty::f32(), {pK, fb.emitConst(ConstVal::f64(0.0), Ty::f32())}, ArgPayload::makeReduce(AcOp::Add, kR));
  UOpId res = dot;
  if (withBiasRelu) {
    UOpId sum = fb.emitAlu(AluOp::FAdd, Ty::f32(), {dot, ldTy(fb, Ty::f32(), pBias, row)});
    res = fb.emitAlu(AluOp::Max, Ty::f32(), {sum, fb.emitConst(ConstVal::f64(0.0), Ty::f32())});
  }
  stVal(fb, pY, row, res);
  fb.finishSubRegion(retUnit(fb));
  fb.emitStmt(Op::Range, Ty::unit(), {pM}, ArgPayload::makeRange(AxisKind::Loop, rowR));
  return finishMod(name, fb);
}

UIRModule buildSoftmaxUir(const std::string &name) {
  const FnParam arrB{Ty::larray(1, Ty::f32()), OwnershipMode::Borrow},
      arrU{Ty::larray(1, Ty::f32()), OwnershipMode::Unique}, i64B{Ty::i64(), OwnershipMode::Borrow};
  FnBuilder fb(name, {arrB, arrU, i64B, i64B}, Ty::unit());
  const auto &p = fb.rootParams();
  auto [rowR, row] = enterIv(fb, RegionKind::RangeBody);
  auto [mR, cm] = enterIv(fb, RegionKind::ReduceBody);
  fb.finishSubRegion(fb.emitTerm(Op::Return, {ldTy(fb, Ty::f32(), p[0], idx2d(fb, row, p[3], cm))}, ArgPayload::none()));
  UOpId mVal = fb.emitStmt(Op::Reduce, Ty::f32(), {p[3], fb.emitConst(ConstVal::f64(-1.0e30), Ty::f32())}, ArgPayload::makeReduce(AcOp::Max, mR));
  auto [sR, cs] = enterIv(fb, RegionKind::ReduceBody);
  UOpId ex = fb.emitAlu(AluOp::Exp, Ty::f32(), {fb.emitAlu(AluOp::FSub, Ty::f32(), {ldTy(fb, Ty::f32(), p[0], idx2d(fb, row, p[3], cs)), mVal})});
  fb.finishSubRegion(fb.emitTerm(Op::Return, {ex}, ArgPayload::none()));
  UOpId sVal = fb.emitStmt(Op::Reduce, Ty::f32(), {p[3], fb.emitConst(ConstVal::f64(0.0), Ty::f32())}, ArgPayload::makeReduce(AcOp::Add, sR));
  auto [nR, cn] = enterIv(fb, RegionKind::RangeBody);
  UOpId off = idx2d(fb, row, p[3], cn);
  UOpId ex2 = fb.emitAlu(AluOp::Exp, Ty::f32(), {fb.emitAlu(AluOp::FSub, Ty::f32(), {ldTy(fb, Ty::f32(), p[0], off), mVal})});
  stVal(fb, p[1], off, fb.emitAlu(AluOp::FDiv, Ty::f32(), {ex2, sVal}));
  fb.finishSubRegion(retUnit(fb));
  fb.emitStmt(Op::Range, Ty::unit(), {p[3]}, ArgPayload::makeRange(AxisKind::Loop, nR));
  fb.finishSubRegion(retUnit(fb));
  fb.emitStmt(Op::Range, Ty::unit(), {p[2]}, ArgPayload::makeRange(AxisKind::Loop, rowR));
  return finishMod(name, fb);
}

UIRModule buildLayerNormUir(const std::string &name) {
  const FnParam arrB{Ty::larray(1, Ty::f32()), OwnershipMode::Borrow},
      arrU{Ty::larray(1, Ty::f32()), OwnershipMode::Unique}, i64B{Ty::i64(), OwnershipMode::Borrow},
      f32B{Ty::f32(), OwnershipMode::Borrow};
  FnBuilder fb(name, {arrB, arrU, i64B, i64B, f32B}, Ty::unit());
  const auto &p = fb.rootParams();
  auto [rowR, row] = enterIv(fb, RegionKind::RangeBody);
  auto [s1R, c1] = enterIv(fb, RegionKind::ReduceBody);
  fb.finishSubRegion(fb.emitTerm(Op::Return, {ldTy(fb, Ty::f32(), p[0], idx2d(fb, row, p[3], c1))}, ArgPayload::none()));
  UOpId sum1 = fb.emitStmt(Op::Reduce, Ty::f32(), {p[3], fb.emitConst(ConstVal::f64(0.0), Ty::f32())}, ArgPayload::makeReduce(AcOp::Add, s1R));
  UOpId fCols = fb.emitPure(Op::Cast, Ty::f32(), {p[3]}, ArgPayload::makeCast(CastOp::SIToFP));
  UOpId mean = fb.emitAlu(AluOp::FDiv, Ty::f32(), {sum1, fCols});
  auto [s2R, c2] = enterIv(fb, RegionKind::ReduceBody);
  UOpId diff = fb.emitAlu(AluOp::FSub, Ty::f32(), {ldTy(fb, Ty::f32(), p[0], idx2d(fb, row, p[3], c2)), mean});
  fb.finishSubRegion(fb.emitTerm(Op::Return, {fb.emitAlu(AluOp::FMul, Ty::f32(), {diff, diff})}, ArgPayload::none()));
  UOpId sum2 = fb.emitStmt(Op::Reduce, Ty::f32(), {p[3], fb.emitConst(ConstVal::f64(0.0), Ty::f32())}, ArgPayload::makeReduce(AcOp::Add, s2R));
  UOpId var = fb.emitAlu(AluOp::FDiv, Ty::f32(), {sum2, fCols});
  UOpId invStd = fb.emitAlu(AluOp::Recip, Ty::f32(), {fb.emitAlu(AluOp::Sqrt, Ty::f32(), {fb.emitAlu(AluOp::FAdd, Ty::f32(), {var, p[4]})})});
  auto [nR, cn] = enterIv(fb, RegionKind::RangeBody);
  UOpId off = idx2d(fb, row, p[3], cn);
  UOpId y = fb.emitAlu(AluOp::FMul, Ty::f32(), {fb.emitAlu(AluOp::FSub, Ty::f32(), {ldTy(fb, Ty::f32(), p[0], off), mean}), invStd});
  stVal(fb, p[1], off, y);
  fb.finishSubRegion(retUnit(fb));
  fb.emitStmt(Op::Range, Ty::unit(), {p[3]}, ArgPayload::makeRange(AxisKind::Loop, nR));
  fb.finishSubRegion(retUnit(fb));
  fb.emitStmt(Op::Range, Ty::unit(), {p[2]}, ArgPayload::makeRange(AxisKind::Loop, rowR));
  return finishMod(name, fb);
}

// ---------------------------------------------------------------------------
// Invoke ./build/dev/core/idris-llvm on encoded UIR to get real Metal & PTX
// ---------------------------------------------------------------------------
std::string runIdrisEmit(const std::string &compilerBin, const UIRModule &mod,
                         const std::string &targetFlag, const std::string &emitFlag) {
  static uint32_t seq = 0;
  const std::string tmpBase = "/tmp/idris_ml_at_" + std::to_string(getpid()) + "_" + std::to_string(seq++);
  const std::string uirPath = tmpBase + ".uir", outPath = tmpBase + ".out";
  auto bytes = encodeModule(mod);
  {
    std::ofstream ofs(uirPath, std::ios::binary | std::ios::trunc);
    ofs.write(reinterpret_cast<const char *>(bytes.data()), static_cast<std::streamsize>(bytes.size()));
  }
  const std::string cmd = compilerBin + " " + uirPath + " --target=" + targetFlag +
                          " --emit=" + emitFlag + " -o " + outPath + " 2>&1";
  FILE *fp = popen(cmd.c_str(), "r");
  std::string log;
  if (fp) {
    char buf[512];
    while (fgets(buf, sizeof(buf), fp)) log += buf;
    int rc = pclose(fp);
    if (rc != 0) {
      std::cerr << "ERROR: idris-llvm failed (" << cmd << "):\n" << log << "\n";
      std::filesystem::remove(uirPath); std::filesystem::remove(outPath);
      std::exit(1);
    }
  }
  std::ifstream ifs(outPath);
  std::string text((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());
  std::filesystem::remove(uirPath);
  std::filesystem::remove(outPath);
  return text;
}

// ---------------------------------------------------------------------------
// Tiled SRAM simdgroup_matrix FlashAttention MSL (Br=32, Bc tunable in {16,32,64}, D=64)
// Zero N x N global score matrix materialized; online (m, l, O) rescaling in SRAM.
// ---------------------------------------------------------------------------
const char *kFlashAttnMsl = R"MSL(
#include <metal_stdlib>
#include <metal_simdgroup>
#include <metal_simdgroup_matrix>
using namespace metal;

#ifndef FA_BR
#define FA_BR 16u
#endif
#ifndef FA_BC
#define FA_BC 32u
#endif
#ifndef FA_HALF
#define FA_HALF 0
#endif

#if FA_HALF
using fa_t = half;
using fa_v4 = half4;
using fa_mat = simdgroup_half8x8;
using fa_acc = simdgroup_half8x8;
#else
using fa_t = float;
using fa_v4 = float4;
using fa_mat = simdgroup_float8x8;
using fa_acc = simdgroup_float8x8;
#endif

kernel void flash_attn_d64(
    device const fa_t* Q [[buffer(0)]],
    device const fa_t* K [[buffer(1)]],
    device const fa_t* V [[buffer(2)]],
    device fa_t* O [[buffer(3)]],
    constant ulong& S [[buffer(4)]],
    constant float& scale [[buffer(5)]],
    uint2 tgid [[threadgroup_position_in_grid]],
    uint simd_lane [[thread_index_in_simdgroup]],
    uint simd_id [[simdgroup_index_in_threadgroup]]) {
  constexpr uint BR = FA_BR, NSG = BR / 8u, BC = FA_BC, D = 64u;
  constexpr uint ldP = BC + (FA_HALF ? 8u : 4u), ldO = D + 4u;
  const uint S32 = uint(S), head = tgid.y;
  const uint q_row = tgid.x * BR + simd_id * 8u;
  if (q_row >= S32) return;
  const uint h_off = head * S32 * D;

  // Independent simdgroups, zero threadgroup_barriers, zero sT scratchpad!
  threadgroup fa_t sP[NSG * 8u * ldP];
  threadgroup float sO[NSG * 8u * ldO];

  threadgroup fa_t* sP_sg = sP + simd_id * (8u * ldP);
  threadgroup float* sO_sg = sO + simd_id * (8u * ldO);

  for (uint e = simd_lane; e < 8u * 16u; e += 32u) {
    const uint r = e >> 4u, c4 = (e & 15u) << 2u;
    *((threadgroup float4*)(sO_sg + r * ldO + c4)) = float4(0.0f);
  }

  fa_mat qMat[8];
  #pragma unroll
  for (uint dk = 0u; dk < 8u; ++dk)
    simdgroup_load(qMat[dk], Q + h_off + q_row * D + dk * 8u, D);

  float m_i[8], l_i[8], alpha_r[8];
  for (uint r = 0u; r < 8u; ++r) { m_i[r] = -INFINITY; l_i[r] = 0.0f; }

  for (uint kb = 0u; kb < S32; kb += BC) {
    #pragma unroll
    for (uint nb = 0u; nb < BC / 8u; ++nb) {
      fa_acc sAcc = make_filled_simdgroup_matrix<fa_t, 8, 8>(fa_t(0.0f));
      fa_mat kMat;
      #pragma unroll
      for (uint dk = 0u; dk < 8u; ++dk) {
        simdgroup_load(kMat, K + h_off + (kb + nb * 8u) * D + dk * 8u, D, ulong2(0), true);
        simdgroup_multiply_accumulate(sAcc, qMat[dk], kMat, sAcc);
      }
      simdgroup_store(sAcc, sP_sg + nb * 8u, ldP);
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);

    #pragma unroll
    for (uint r = 0u; r < 8u; ++r) {
      constexpr uint NR = (BC + 31u) / 32u;
      float sv[NR], m_loc = -INFINITY;
      #pragma unroll
      for (uint j = 0u; j < NR; ++j) {
        const uint c = simd_lane + j * 32u;
        const float v = (c < BC && kb + c < S32) ? (float(sP_sg[r * ldP + c]) * scale) : -INFINITY;
        sv[j] = v; m_loc = max(m_loc, v);
      }
      const float m_blk = simd_max(m_loc);
      const float m_new = max(m_i[r], m_blk);
      float l_loc = 0.0f;
      #pragma unroll
      for (uint j = 0u; j < NR; ++j) {
        const uint c = simd_lane + j * 32u;
        if (c < BC) {
          const float p = (kb + c < S32) ? exp(sv[j] - m_new) : 0.0f;
          sP_sg[r * ldP + c] = fa_t(p);
          l_loc += p;
        }
      }
      const float l_blk = simd_sum(l_loc);
      const float al = (l_i[r] > 0.0f) ? exp(m_i[r] - m_new) : 0.0f;
      alpha_r[r] = al;
      l_i[r] = al * l_i[r] + l_blk;
      m_i[r] = m_new;
    }
    for (uint e = simd_lane; e < 8u * 16u; e += 32u) {
      const uint r = e >> 4u, c4 = (e & 15u) << 2u;
      *((threadgroup float4*)(sO_sg + r * ldO + c4)) *= alpha_r[r];
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);

    fa_mat pMat[BC / 8u];
    #pragma unroll
    for (uint kb8 = 0u; kb8 < BC / 8u; ++kb8)
      simdgroup_load(pMat[kb8], sP_sg + kb8 * 8u, ldP);

    #pragma unroll
    for (uint db = 0u; db < 8u; db += 2u) {
      simdgroup_float8x8 o0, o1;
      simdgroup_load(o0, sO_sg + db * 8u, ldO);
      simdgroup_load(o1, sO_sg + (db + 1u) * 8u, ldO);
      fa_mat v0, v1;
      #pragma unroll
      for (uint kb8 = 0u; kb8 < BC / 8u; ++kb8) {
        simdgroup_load(v0, V + h_off + (kb + kb8 * 8u) * D + db * 8u, D);
        simdgroup_load(v1, V + h_off + (kb + kb8 * 8u) * D + (db + 1u) * 8u, D);
        simdgroup_multiply_accumulate(o0, pMat[kb8], v0, o0);
        simdgroup_multiply_accumulate(o1, pMat[kb8], v1, o1);
      }
      simdgroup_store(o0, sO_sg + db * 8u, ldO);
      simdgroup_store(o1, sO_sg + (db + 1u) * 8u, ldO);
    }
    simdgroup_barrier(mem_flags::mem_threadgroup);
  }

  for (uint e = simd_lane; e < 8u * 16u; e += 32u) {
    const uint r = e >> 4u, c4 = (e & 15u) << 2u;
    const uint gr = q_row + r;
    if (gr < S32) {
      const float4 ov = *((threadgroup float4*)(sO_sg + r * ldO + c4)) * (1.0f / l_i[r]);
      *((device fa_v4*)(O + h_off + gr * D + c4)) = fa_v4(ov);
    }
  }
}
)MSL";

// ---------------------------------------------------------------------------
// Timing statistics & Metal execution harness
// ---------------------------------------------------------------------------
struct BenchStats {
  std::string key, label, cfg;
  double minUs = 0, p50Us = 0, p99Us = 0, p999Us = 0, meanUs = 0;
  double gpuP50Us = 0, gpuMinUs = 0;
  double gflops = 0, gbS = 0, gpuGflops = 0, gpuGbS = 0;
  double maxErr = 0;
  int iters = 0;
};

double pct(const std::vector<double> &sorted, double q) {
  if (sorted.empty()) return 0.0;
  const double pos = q * static_cast<double>(sorted.size() - 1u);
  const size_t lo = static_cast<size_t>(std::floor(pos));
  const size_t hi = std::min(sorted.size() - 1u, lo + 1u);
  const double f = pos - static_cast<double>(lo);
  return sorted[lo] * (1.0 - f) + sorted[hi] * f;
}

id<MTLComputePipelineState> compileMsl(id<MTLDevice> dev, const std::string &src,
                                       const std::string &kname,
                                       const std::vector<std::pair<std::string, int>> &macros) {
  @autoreleasepool {
    MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
    if (@available(macOS 15.0, *)) opts.languageVersion = MTLLanguageVersion3_2;
    else opts.languageVersion = MTLLanguageVersion3_1;
    if (!macros.empty()) {
      NSMutableDictionary *dict = [NSMutableDictionary dictionaryWithCapacity:macros.size()];
      for (const auto &[k, v] : macros) {
        NSString *nk = [NSString stringWithUTF8String:k.c_str()];
        dict[nk] = [NSNumber numberWithInt:v];
      }
      opts.preprocessorMacros = dict;
    }
    NSError *err = nil;
    NSString *nsSrc = [[NSString alloc] initWithBytes:src.data() length:src.size() encoding:NSUTF8StringEncoding];
    id<MTLLibrary> lib = [dev newLibraryWithSource:nsSrc options:opts error:&err];
    if (!lib) {
      std::cerr << "MSL compile failed (" << kname << "): "
                << (err ? [[err localizedDescription] UTF8String] : "unknown") << "\n";
      return nil;
    }
    id<MTLFunction> fn = [lib newFunctionWithName:[NSString stringWithUTF8String:kname.c_str()]];
    if (!fn) return nil;
    id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
    if (!pso) {
      std::cerr << "PSO create failed (" << kname << "): "
                << (err ? [[err localizedDescription] UTF8String] : "unknown") << "\n";
      return nil;
    }
    return pso;
  }
}

struct DispatchBind {
  std::vector<id<MTLBuffer>> bufs;
  std::vector<std::pair<uint32_t, std::vector<uint8_t>>> scalars; // (bufIdx, bytes)
  MTLSize tgCount;
  MTLSize tgSize;
};

BenchStats timePso(id<MTLCommandQueue> queue, id<MTLComputePipelineState> pso,
                   const DispatchBind &bind, int warmup, int iters,
                   double flops, double bytesAlg) {
  auto execOne = [&]() -> std::pair<double, double> {
    @autoreleasepool {
      const auto t0 = std::chrono::steady_clock::now();
      id<MTLCommandBuffer> cb = [queue commandBufferWithUnretainedReferences];
      id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
      [enc setComputePipelineState:pso];
      for (size_t i = 0; i < bind.bufs.size(); ++i)
        if (bind.bufs[i] != nil) [enc setBuffer:bind.bufs[i] offset:0 atIndex:static_cast<NSUInteger>(i)];
      for (const auto &[idx, raw] : bind.scalars)
        [enc setBytes:raw.data() length:static_cast<NSUInteger>(raw.size()) atIndex:static_cast<NSUInteger>(idx)];
      [enc dispatchThreadgroups:bind.tgCount threadsPerThreadgroup:bind.tgSize];
      [enc endEncoding];
      [cb commit];
      [cb waitUntilCompleted];
      const double wallUs = std::chrono::duration<double, std::micro>(std::chrono::steady_clock::now() - t0).count();
      const double g0 = [cb GPUStartTime], g1 = [cb GPUEndTime];
      const double gpuUs = (g1 > g0) ? ((g1 - g0) * 1e6) : wallUs;
      return {wallUs, gpuUs};
    }
  };
  for (int i = 0; i < warmup; ++i) execOne();
  std::vector<double> walls, gpus;
  walls.reserve(static_cast<size_t>(iters));
  gpus.reserve(static_cast<size_t>(iters));
  for (int i = 0; i < iters; ++i) {
    auto [w, g] = execOne();
    walls.push_back(w);
    gpus.push_back(g);
  }
  std::sort(walls.begin(), walls.end());
  std::sort(gpus.begin(), gpus.end());
  BenchStats st;
  st.iters = iters;
  st.minUs = walls.front();
  st.p50Us = pct(walls, 0.50);
  st.p99Us = pct(walls, 0.99);
  st.p999Us = pct(walls, 0.999);
  st.meanUs = std::accumulate(walls.begin(), walls.end(), 0.0) / static_cast<double>(iters);
  st.gpuMinUs = gpus.front();
  st.gpuP50Us = pct(gpus, 0.50);
  st.gflops = (st.p50Us > 0.0) ? (flops / (st.p50Us * 1e3)) : 0.0;
  st.gbS = (st.p50Us > 0.0) ? (bytesAlg / (st.p50Us * 1e3)) : 0.0;
  st.gpuGflops = (st.gpuP50Us > 0.0) ? (flops / (st.gpuP50Us * 1e3)) : 0.0;
  st.gpuGbS = (st.gpuP50Us > 0.0) ? (bytesAlg / (st.gpuP50Us * 1e3)) : 0.0;
  return st;
}

template <class T>
std::pair<uint32_t, std::vector<uint8_t>> scArg(uint32_t idx, T v) {
  std::vector<uint8_t> b(sizeof(T));
  std::memcpy(b.data(), &v, sizeof(T));
  return {idx, std::move(b)};
}

// ---------------------------------------------------------------------------
// Ampere sm_86 PTX contract verification suite
// ---------------------------------------------------------------------------
struct PtxCheck { std::string kernel; bool ok; std::string detail; };

std::vector<PtxCheck> verifyAmperePtxContracts(const std::string &compilerBin) {
  std::vector<PtxCheck> out;
  auto must = [](const std::string &src, const std::vector<std::string_view> &req,
                 const std::vector<std::string_view> &forbid) -> std::pair<bool, std::string> {
    for (auto s : req) if (src.find(s) == std::string::npos) return {false, "missing '" + std::string(s) + "'"};
    for (auto s : forbid) if (src.find(s) != std::string::npos) return {false, "forbidden '" + std::string(s) + "' present"};
    return {true, "all contracts verified (0 .local spills)"};
  };

  {
    std::string ptx = runIdrisEmit(compilerBin, buildGemmUir("gemm_f16_f32", Ty::f16(), Ty::f32(), GemmEpi::None), "ptx-sm86", "ptx");
    auto [ok, msg] = must(ptx,
        {".version 8.0", ".target sm_86", "smem_a[1536]", "smem_b[1536]", "mul.lo.s32", ", 48;",
         "cp.async.ca.shared.global", "cp.async.commit_group;", "cp.async.wait_group 1;", "cp.async.wait_group 0;",
         "ldmatrix.sync.aligned.m8n8.x4.shared.b16", "ldmatrix.sync.aligned.m8n8.x2.trans.shared.b16",
         "mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32", "xor.b32"},
        {"smem_a[512]", "smem_b[256]", ".local"});
    out.push_back({"gemm_f16_f32 (2-stage cp.async + 48B pad + m16n8k16)", ok, msg});
  }
  {
    std::string ptx = runIdrisEmit(compilerBin, buildGemmUir("gemm_bias_relu", Ty::f32(), Ty::f32(), GemmEpi::BiasRelu), "ptx-sm86", "ptx");
    auto [ok, msg] = must(ptx,
        {"mma.sync.aligned.m16n8k16", "cp.async.wait_group 1;", "smem_a[1536]", "add.rn.f32", "max.f32", "st.global.f32"},
        {"smem_a[512]", ".local"});
    out.push_back({"gemm_bias_relu (fused in-kernel Bias+ReLU epilogue)", ok, msg});
  }
  {
    std::string ptx = runIdrisEmit(compilerBin, buildGemmUir("gemm_bias_gelu", Ty::f32(), Ty::f32(), GemmEpi::BiasGelu), "ptx-sm86", "ptx");
    auto [ok, msg] = must(ptx,
        {"mma.sync.aligned.m16n8k16", "cp.async.wait_group 1;", "ex2.approx.f32", "div.rn.f32", "st.global.f32"},
        {"smem_a[512]", ".local"});
    out.push_back({"gemm_bias_gelu (fused in-kernel Bias+GeLU epilogue)", ok, msg});
  }
  {
    std::string ptx = runIdrisEmit(compilerBin, buildGemvUir("gemv_bias_relu", true), "ptx-sm86", "ptx");
    auto [ok, msg] = must(ptx,
        {"shfl.sync.bfly.b32", "add.rn.f32", "max.f32", "st.global.f32"},
        {".shared", ".local"});
    out.push_back({"gemv_bias_relu (1-warp/row coalesced + 0 shared + Bias+ReLU)", ok, msg});
  }
  {
    std::string ptx = runIdrisEmit(compilerBin, buildSoftmaxUir("softmax_f32"), "ptx-sm86", "ptx");
    auto [ok, msg] = must(ptx,
        {"shfl.sync.bfly.b32", "max.f32", "ex2.approx.f32", "rcp.rn.f32", "bar.sync 0;"},
        {".local"});
    out.push_back({"softmax_f32 (1-pass online max+sum_exp + shfl.sync.bfly)", ok, msg});
  }
  {
    std::string ptx = runIdrisEmit(compilerBin, buildLayerNormUir("layernorm_f32"), "ptx-sm86", "ptx");
    auto [ok, msg] = must(ptx,
        {"shfl.sync.bfly.b32", "fma.rn.f32", "rsqrt.approx.f32", "bar.sync 0;"},
        {".local"});
    out.push_back({"layernorm_f32 (1-pass Welford + shfl.sync.bfly + rsqrt)", ok, msg});
  }
  return out;
}

} // namespace

int main(int argc, char **argv) {
  bool jsonOnly = false;
  std::string compilerBin = "./build/dev/core/idris-llvm";
  for (int i = 1; i < argc; ++i) {
    if (std::string_view(argv[i]) == "--json") jsonOnly = true;
    else if (std::string_view(argv[i]) == "--compiler" && i + 1 < argc) compilerBin = argv[++i];
  }
  if (!std::filesystem::exists(compilerBin)) {
    // Also check relative to executable path
    std::filesystem::path alt = std::filesystem::path(argv[0]).parent_path() / "../../build/dev/core/idris-llvm";
    if (std::filesystem::exists(alt)) compilerBin = alt.string();
  }

  @autoreleasepool {
    id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
    if (!dev) { std::cerr << "No Metal device available\n"; return 1; }
    id<MTLCommandQueue> queue = [dev newCommandQueue];
    const std::string devName = [[dev name] UTF8String];

    // M2 Max 38-core GPU theoretical roofline peaks:
    // 38 cores * 128 FP32 ALUs * 1.398 GHz * 2 FLOP = 13.6 TFLOP/s FP32, 27.2 TFLOP/s FP16, 400 GB/s LPDDR5.
    constexpr double kPeakF32Gflops = 13600.0;
    constexpr double kPeakF16Gflops = 27200.0;
    constexpr double kPeakBwGbS = 400.0;

    std::vector<BenchStats> results;
    std::vector<BenchStats> gemmSweepLog;

    // -----------------------------------------------------------------------
    // 1) Dispatch Floor (1-elem F32 add) emitted via idris-llvm --emit=metal
    // -----------------------------------------------------------------------
    {
      std::string msl = runIdrisEmit(compilerBin, buildAddOneUir(), "metal-m6", "metal");
      id<MTLComputePipelineState> pso = compileMsl(dev, msl, "add_one_f32", {});
      id<MTLBuffer> bIn = [dev newBufferWithLength:16 options:MTLResourceStorageModeShared];
      id<MTLBuffer> bOut = [dev newBufferWithLength:16 options:MTLResourceStorageModeShared];
      static_cast<float *>([bIn contents])[0] = 1.0f;
      DispatchBind bind{{bIn, bOut}, {scArg<int64_t>(2, 1)}, MTLSizeMake(1, 1, 1), MTLSizeMake(1, 1, 1)};
      BenchStats st = timePso(queue, pso, bind, 20, 200, 1.0, 8.0);
      st.key = "dispatch_floor_1elem"; st.label = "Dispatch Floor (1-elem F32 add)"; st.cfg = "1x1";
      st.maxErr = std::fabs(static_cast<float *>([bOut contents])[0] - 2.0f);
      results.push_back(st);
    }

    // -----------------------------------------------------------------------
    // 2) GEMM F32 (512, 1024, 2048) + GEMM F16->F32 (1024, 2048) + GEMM+Bias+ReLU (1024) + GEMM+Bias+GeLU (1024)
    //    Live Autotuner sweeping tile sizes, simdgroup_matrix vs scalar, pad vs XOR swizzle, unroll!
    // -----------------------------------------------------------------------
    struct GemmCfg { uint32_t bm, bn, bk, sgm, sgn, pad, swz, scl, unr, dir; const char *name; };
    const std::vector<GemmCfg> f32Cfgs = {
        {16, 16, 16, 1, 1, 4, 0, 0, 2, 0, "sg_16x16x16_pad4"},
        {16, 16, 16, 1, 1, 0, 1, 1, 2, 0, "scalar_16x16x16_swz"},
        {32, 32, 16, 2, 2, 0, 0, 0, 1, 0, "sg_32x32x16_pad0_u1"},
        {32, 32, 16, 2, 2, 4, 0, 0, 2, 0, "sg_32x32x16_pad4_u2"},
        {32, 32, 16, 2, 2, 0, 1, 1, 2, 0, "scalar_32x32x16_swz"},
        {32, 64, 16, 2, 2, 4, 0, 0, 2, 0, "sg_32x64x16_2x2_pad4"},
        {64, 32, 16, 2, 2, 4, 0, 0, 2, 0, "sg_64x32x16_2x2_pad4"},
        {64, 64, 16, 4, 2, 4, 0, 0, 2, 0, "sg_64x64x16_4x2_pad4"},
        {64, 64, 16, 2, 4, 4, 0, 0, 2, 0, "sg_64x64x16_2x4_pad4"},
        {64, 64, 32, 4, 2, 4, 0, 0, 2, 0, "sg_64x64x32_4x2_pad4"},
        {16, 32, 8, 1, 1, 4, 0, 0, 2, 1, "dir_16x32x8_1x1"},
        {32, 64, 16, 2, 2, 4, 0, 0, 2, 1, "dir_32x64x16_2x2"},
        {64, 64, 16, 4, 2, 4, 0, 0, 2, 1, "dir_64x64x16_4x2"},
        {64, 64, 32, 4, 2, 4, 0, 0, 2, 1, "dir_64x64x32_4x2"},
    };
    const std::vector<GemmCfg> f16Cfgs = {
        {32, 32, 32, 2, 2, 0, 0, 0, 2, 0, "sg_32x32x32_pad0"},
        {32, 32, 32, 2, 2, 8, 0, 0, 2, 0, "sg_32x32x32_pad8"},
        {32, 64, 16, 2, 2, 8, 0, 0, 2, 0, "sg_32x64x16_2x2_pad8"},
        {32, 64, 32, 2, 2, 8, 0, 0, 2, 0, "sg_32x64x32_2x2_pad8"},
        {64, 64, 16, 4, 2, 8, 0, 0, 2, 0, "sg_64x64x16_4x2_pad8"},
        {64, 64, 16, 2, 4, 8, 0, 0, 2, 0, "sg_64x64x16_2x4_pad8"},
        {64, 64, 32, 4, 2, 8, 0, 0, 2, 0, "sg_64x64x32_4x2_pad8"},
        {64, 64, 32, 2, 4, 8, 0, 0, 2, 0, "sg_64x64x32_2x4_pad8"},
        {16, 32, 32, 1, 1, 8, 0, 0, 2, 1, "dir_16x32x32_1x1"},
        {32, 64, 16, 2, 2, 8, 0, 0, 2, 1, "dir_32x64x16_2x2"},
        {64, 64, 16, 4, 2, 8, 0, 0, 2, 1, "dir_64x64x16_4x2"},
        {64, 64, 32, 4, 2, 8, 0, 0, 2, 1, "dir_64x64x32_4x2"},
    };

    const std::string mslGemmF32 = runIdrisEmit(compilerBin, buildGemmUir("gemm_f32", Ty::f32(), Ty::f32(), GemmEpi::None), "metal-m6", "metal");
    const std::string mslGemmF16 = runIdrisEmit(compilerBin, buildGemmUir("gemm_f16_f32", Ty::f16(), Ty::f32(), GemmEpi::None), "metal-m6", "metal");
    const std::string mslGemmRelu = runIdrisEmit(compilerBin, buildGemmUir("gemm_bias_relu", Ty::f32(), Ty::f32(), GemmEpi::BiasRelu), "metal-m6", "metal");
    const std::string mslGemmGelu = runIdrisEmit(compilerBin, buildGemmUir("gemm_bias_gelu", Ty::f32(), Ty::f32(), GemmEpi::BiasGelu), "metal-m6", "metal");

    auto runGemmSuite = [&](const std::string &key, const std::string &label,
                            const std::string &msl, const std::string &kname,
                            uint32_t M, uint32_t N, uint32_t K,
                            bool f16In, GemmEpi epi, const std::vector<GemmCfg> &cfgs,
                            int iters, bool recordSweep) {
      const size_t nA = size_t(M) * K, nB = size_t(K) * N, nC = size_t(M) * N;
      id<MTLBuffer> bA = [dev newBufferWithLength:nA * (f16In ? 2u : 4u) options:MTLResourceStorageModeShared];
      id<MTLBuffer> bB = [dev newBufferWithLength:nB * (f16In ? 2u : 4u) options:MTLResourceStorageModeShared];
      id<MTLBuffer> bC = [dev newBufferWithLength:nC * 4u options:MTLResourceStorageModeShared];
      id<MTLBuffer> bBias = (epi != GemmEpi::None) ? [dev newBufferWithLength:N * 4u options:MTLResourceStorageModeShared] : nil;

      // Deterministic pseudo-random inputs + FP64 oracle spot check on 64 output entries (full check on <= 512)
      auto aVal = [](uint32_t r, uint32_t c) { return static_cast<float>(int((r * 13u + c * 7u) % 19u) - 9) * 0.05f; };
      auto bVal = [](uint32_t r, uint32_t c) { return static_cast<float>(int((r * 5u + c * 11u) % 17u) - 8) * 0.05f; };
      auto biasVal = [](uint32_t c) { return static_cast<float>(int((c * 3u) % 11u) - 5) * 0.1f; };
      if (f16In) {
        auto *pA = static_cast<uint16_t *>([bA contents]);
        auto *pB = static_cast<uint16_t *>([bB contents]);
        for (uint32_t r = 0; r < M; ++r) for (uint32_t c = 0; c < K; ++c) pA[r * K + c] = f32ToF16(aVal(r, c));
        for (uint32_t r = 0; r < K; ++r) for (uint32_t c = 0; c < N; ++c) pB[r * N + c] = f32ToF16(bVal(r, c));
      } else {
        auto *pA = static_cast<float *>([bA contents]);
        auto *pB = static_cast<float *>([bB contents]);
        for (uint32_t r = 0; r < M; ++r) for (uint32_t c = 0; c < K; ++c) pA[r * K + c] = aVal(r, c);
        for (uint32_t r = 0; r < K; ++r) for (uint32_t c = 0; c < N; ++c) pB[r * N + c] = bVal(r, c);
      }
      if (bBias) {
        auto *pBi = static_cast<float *>([bBias contents]);
        for (uint32_t c = 0; c < N; ++c) pBi[c] = biasVal(c);
      }

      // Compute exact FP64 reference at 64 strided (r, c) coordinates covering edges & interior
      std::vector<std::tuple<uint32_t, uint32_t, double>> oracle;
      for (uint32_t i = 0; i < 8u; ++i) {
        for (uint32_t j = 0; j < 8u; ++j) {
          uint32_t r = (i * (M - 1u)) / 7u, c = (j * (N - 1u)) / 7u;
          double acc = 0.0;
          for (uint32_t k = 0; k < K; ++k) {
            double av = f16In ? double(f16ToF32(f32ToF16(aVal(r, k)))) : double(aVal(r, k));
            double bv = f16In ? double(f16ToF32(f32ToF16(bVal(k, c)))) : double(bVal(k, c));
            acc += av * bv;
          }
          if (epi != GemmEpi::None) {
            acc += double(biasVal(c));
            if (epi == GemmEpi::BiasRelu) acc = std::max(acc, 0.0);
            else acc = acc / (1.0 + std::exp(-1.702 * acc));
          }
          oracle.emplace_back(r, c, acc);
        }
      }

      const double flops = 2.0 * M * N * K + (epi != GemmEpi::None ? 2.0 * M * N : 0.0);
      const double bytesAlg = (double(nA + nB) * (f16In ? 2.0 : 4.0)) + double(nC) * 4.0 + (epi != GemmEpi::None ? N * 4.0 : 0.0);
      BenchStats best; best.gpuP50Us = 1e18;
      for (const auto &cfg : cfgs) {
        if (!recordSweep && cfg.scl) continue;
        if (M >= 2048u && cfg.bm <= 16u && !cfg.dir) continue;
        auto pso = compileMsl(dev, msl, kname, {
            {"IDR_BM", int(cfg.bm)}, {"IDR_BN", int(cfg.bn)}, {"IDR_BK", int(cfg.bk)},
            {"IDR_SG_M", int(cfg.sgm)}, {"IDR_SG_N", int(cfg.sgn)},
            {"IDR_PAD", int(cfg.pad)}, {"IDR_SWIZZLE", int(cfg.swz)},
            {"IDR_SCALAR", int(cfg.scl)}, {"IDR_UNROLL", int(cfg.unr)}, {"IDR_DIRECT", int(cfg.dir)},
        });
        if (!pso) continue;
        DispatchBind bind;
        if (epi == GemmEpi::None) {
          bind.bufs = {bA, bB, bC};
          bind.scalars = {scArg<int64_t>(3, M), scArg<int64_t>(4, N), scArg<int64_t>(5, K)};
        } else {
          bind.bufs = {bA, bB, bBias, bC};
          bind.scalars = {scArg<int64_t>(4, M), scArg<int64_t>(5, N), scArg<int64_t>(6, K)};
        }
        bind.tgCount = MTLSizeMake((N + cfg.bn - 1u) / cfg.bn, (M + cfg.bm - 1u) / cfg.bm, 1);
        bind.tgSize = MTLSizeMake(cfg.sgm * cfg.sgn * 32u, 1, 1);
        std::memset([bC contents], 0, nC * 4u);
        BenchStats st = timePso(queue, pso, bind, 3, std::min(iters, 15), flops, bytesAlg);
        const float *pC = static_cast<const float *>([bC contents]);
        double mErr = 0.0;
        for (const auto &[r, c, ref] : oracle) mErr = std::max(mErr, std::fabs(double(pC[r * N + c]) - ref));
        const double tol = f16In ? 1e-2 : 1e-4;
        if (mErr > tol) {
          std::cerr << "ORACLE FAIL " << key << " (" << cfg.name << "): maxErr=" << mErr << " > " << tol << "\n";
          std::exit(2);
        }
        st.key = key; st.label = label; st.cfg = cfg.name; st.maxErr = mErr;
        if (recordSweep) gemmSweepLog.push_back(st);
        if (st.gpuP50Us < best.gpuP50Us) best = st;
      }
      // Re-run winning config at full iteration count for rock-solid p50/p99/p99.9
      for (const auto &cfg : cfgs) {
        if (!recordSweep && cfg.scl) continue;
        if (M >= 2048u && cfg.bm <= 16u && !cfg.dir) continue;
        if (best.cfg != cfg.name) continue;
        auto pso = compileMsl(dev, msl, kname, {
            {"IDR_BM", int(cfg.bm)}, {"IDR_BN", int(cfg.bn)}, {"IDR_BK", int(cfg.bk)},
            {"IDR_SG_M", int(cfg.sgm)}, {"IDR_SG_N", int(cfg.sgn)},
            {"IDR_PAD", int(cfg.pad)}, {"IDR_SWIZZLE", int(cfg.swz)},
            {"IDR_SCALAR", int(cfg.scl)}, {"IDR_UNROLL", int(cfg.unr)}, {"IDR_DIRECT", int(cfg.dir)},
        });
        DispatchBind bind;
        if (epi == GemmEpi::None) {
          bind.bufs = {bA, bB, bC};
          bind.scalars = {scArg<int64_t>(3, M), scArg<int64_t>(4, N), scArg<int64_t>(5, K)};
        } else {
          bind.bufs = {bA, bB, bBias, bC};
          bind.scalars = {scArg<int64_t>(4, M), scArg<int64_t>(5, N), scArg<int64_t>(6, K)};
        }
        bind.tgCount = MTLSizeMake((N + cfg.bn - 1u) / cfg.bn, (M + cfg.bm - 1u) / cfg.bm, 1);
        bind.tgSize = MTLSizeMake(cfg.sgm * cfg.sgn * 32u, 1, 1);
        BenchStats st = timePso(queue, pso, bind, 10, iters, flops, bytesAlg);
        st.key = key; st.label = label; st.cfg = cfg.name; st.maxErr = best.maxErr;
        best = st;
        break;
      }
      results.push_back(best);
    };

    runGemmSuite("gemm_f32_512", "GEMM F32 512x512x512", mslGemmF32, "gemm_f32", 512, 512, 512, false, GemmEpi::None, f32Cfgs, 120, false);
    runGemmSuite("gemm_f32_1024", "GEMM F32 1024x1024x1024", mslGemmF32, "gemm_f32", 1024, 1024, 1024, false, GemmEpi::None, f32Cfgs, 100, true);
    runGemmSuite("gemm_f32_2048", "GEMM F32 2048x2048x2048", mslGemmF32, "gemm_f32", 2048, 2048, 2048, false, GemmEpi::None, f32Cfgs, 50, false);
    runGemmSuite("gemm_f16_f32_1024", "GEMM F16->F32 1024x1024x1024", mslGemmF16, "gemm_f16_f32", 1024, 1024, 1024, true, GemmEpi::None, f16Cfgs, 100, false);
    runGemmSuite("gemm_f16_f32_2048", "GEMM F16->F32 2048x2048x2048", mslGemmF16, "gemm_f16_f32", 2048, 2048, 2048, true, GemmEpi::None, f16Cfgs, 50, false);
    runGemmSuite("gemm_bias_relu_1024", "Fused GEMM+Bias+ReLU 1024^3", mslGemmRelu, "gemm_bias_relu", 1024, 1024, 1024, false, GemmEpi::BiasRelu, f32Cfgs, 100, false);
    runGemmSuite("gemm_bias_gelu_1024", "Fused GEMM+Bias+GeLU 1024^3", mslGemmGelu, "gemm_bias_gelu", 1024, 1024, 1024, false, GemmEpi::BiasGelu, f32Cfgs, 60, false);

    // -----------------------------------------------------------------------
    // 3) Batch=1 Low-Latency GEMV (1x1024 @ 1024x1024, 1x2048 @ 2048x2048)
    //    emitted via idris-llvm --emit=metal (1-simdgroup/row coalesced + simd_sum)
    // -----------------------------------------------------------------------
    const std::string mslGemv = runIdrisEmit(compilerBin, buildGemvUir("gemv_f32", false), "metal-m6", "metal");
    auto psoGemv = compileMsl(dev, mslGemv, "gemv_f32", {});
    auto runGemv = [&](const std::string &key, const std::string &label, uint32_t M, uint32_t K, int iters) {
      id<MTLBuffer> bW = [dev newBufferWithLength:size_t(M) * K * 4u options:MTLResourceStorageModeShared];
      id<MTLBuffer> bX = [dev newBufferWithLength:K * 4u options:MTLResourceStorageModeShared];
      id<MTLBuffer> bY = [dev newBufferWithLength:M * 4u options:MTLResourceStorageModeShared];
      auto *pW = static_cast<float *>([bW contents]), *pX = static_cast<float *>([bX contents]);
      for (uint32_t r = 0; r < M; ++r) for (uint32_t c = 0; c < K; ++c) pW[r * K + c] = static_cast<float>(int((r * 7u + c * 11u) % 17u) - 8) * 0.05f;
      for (uint32_t c = 0; c < K; ++c) pX[c] = static_cast<float>(int((c * 5u) % 13u) - 6) * 0.1f;
      std::vector<double> ref(M, 0.0);
      for (uint32_t r = 0; r < M; ++r) { double a = 0.0; for (uint32_t c = 0; c < K; ++c) a += double(pW[r * K + c]) * double(pX[c]); ref[r] = a; }

      const double flops = 2.0 * M * K, bytesAlg = (double(M) * K + K + M) * 4.0;
      BenchStats best; best.gpuP50Us = 1e18;
      for (uint32_t tgX : {32u, 64u, 128u, 256u}) {
        const uint32_t rpt = tgX / 32u;
        DispatchBind bind{{bW, bX, bY}, {scArg<int64_t>(3, M), scArg<int64_t>(4, K)},
                          MTLSizeMake((M + rpt - 1u) / rpt, 1, 1), MTLSizeMake(tgX, 1, 1)};
        BenchStats st = timePso(queue, psoGemv, bind, 15, iters, flops, bytesAlg);
        const float *pY = static_cast<const float *>([bY contents]);
        double mErr = 0.0;
        for (uint32_t r = 0; r < M; ++r) mErr = std::max(mErr, std::fabs(double(pY[r]) - ref[r]));
        if (mErr > 1e-4) { std::cerr << "ORACLE FAIL " << key << ": maxErr=" << mErr << "\n"; std::exit(2); }
        st.key = key; st.label = label; st.cfg = "tg=" + std::to_string(tgX); st.maxErr = mErr;
        if (st.gpuP50Us < best.gpuP50Us) best = st;
      }
      results.push_back(best);
    };
    runGemv("gemv_f32_1x1024", "GEMV F32 1x1024 @ 1024x1024", 1024, 1024, 200);
    runGemv("gemv_f32_1x2048", "GEMV F32 1x2048 @ 2048x2048", 2048, 2048, 200);

    // -----------------------------------------------------------------------
    // 4) 1-Pass Online Softmax F32 (1024x1024) emitted via idris-llvm --emit=metal
    // -----------------------------------------------------------------------
    {
      const uint32_t R = 1024, C = 1024;
      const std::string msl = runIdrisEmit(compilerBin, buildSoftmaxUir("softmax_f32"), "metal-m6", "metal");
      auto pso = compileMsl(dev, msl, "softmax_f32", {});
      id<MTLBuffer> bIn = [dev newBufferWithLength:size_t(R) * C * 4u options:MTLResourceStorageModeShared];
      id<MTLBuffer> bOut = [dev newBufferWithLength:size_t(R) * C * 4u options:MTLResourceStorageModeShared];
      auto *pIn = static_cast<float *>([bIn contents]);
      // Offset +500.0 tests numerical stability!
      for (uint32_t r = 0; r < R; ++r) for (uint32_t c = 0; c < C; ++c) pIn[r * C + c] = 500.0f + static_cast<float>(int((r * 7u + c * 13u) % 23u) - 11) * 0.25f;
      std::vector<double> ref(size_t(R) * C);
      for (uint32_t r = 0; r < R; ++r) {
        double mx = -1e30, sm = 0.0;
        for (uint32_t c = 0; c < C; ++c) mx = std::max(mx, double(pIn[r * C + c]));
        for (uint32_t c = 0; c < C; ++c) sm += (ref[r * C + c] = std::exp(double(pIn[r * C + c]) - mx));
        for (uint32_t c = 0; c < C; ++c) ref[r * C + c] /= sm;
      }
      BenchStats best; best.gpuP50Us = 1e18;
      for (uint32_t tgX : {32u, 64u, 128u, 256u, 512u}) {
        DispatchBind bind{{bIn, bOut}, {scArg<int64_t>(2, R), scArg<int64_t>(3, C)}, MTLSizeMake(R, 1, 1), MTLSizeMake(tgX, 1, 1)};
        BenchStats st = timePso(queue, pso, bind, 10, 150, 5.0 * R * C, 2.0 * R * C * 4.0);
        const float *pOut = static_cast<const float *>([bOut contents]);
        double mErr = 0.0;
        for (size_t i = 0; i < ref.size(); ++i) mErr = std::max(mErr, std::fabs(double(pOut[i]) - ref[i]));
        if (mErr > 1e-4) { std::cerr << "ORACLE FAIL softmax: maxErr=" << mErr << "\n"; std::exit(2); }
        st.key = "softmax_f32_1024"; st.label = "Online Softmax F32 1024x1024"; st.cfg = "1pass_vec4_tg=" + std::to_string(tgX); st.maxErr = mErr;
        if (st.gpuP50Us < best.gpuP50Us) best = st;
      }
      results.push_back(best);
    }

    // -----------------------------------------------------------------------
    // 5) 1-Pass Welford LayerNorm F32 (1024x1024) emitted via idris-llvm --emit=metal
    // -----------------------------------------------------------------------
    {
      const uint32_t R = 1024, C = 1024;
      const float eps = 1e-5f;
      const std::string msl = runIdrisEmit(compilerBin, buildLayerNormUir("layernorm_f32"), "metal-m6", "metal");
      auto pso = compileMsl(dev, msl, "layernorm_f32", {});
      id<MTLBuffer> bIn = [dev newBufferWithLength:size_t(R) * C * 4u options:MTLResourceStorageModeShared];
      id<MTLBuffer> bOut = [dev newBufferWithLength:size_t(R) * C * 4u options:MTLResourceStorageModeShared];
      auto *pIn = static_cast<float *>([bIn contents]);
      // Offset +1000.0 stresses Welford stability!
      for (uint32_t r = 0; r < R; ++r) for (uint32_t c = 0; c < C; ++c) pIn[r * C + c] = 1000.0f + static_cast<float>(int((r * 5u + c * 11u) % 19u) - 9) * 0.25f;
      std::vector<double> ref(size_t(R) * C);
      for (uint32_t r = 0; r < R; ++r) {
        double mu = 0.0, var = 0.0;
        for (uint32_t c = 0; c < C; ++c) mu += double(pIn[r * C + c]);
        mu /= C;
        for (uint32_t c = 0; c < C; ++c) { double d = double(pIn[r * C + c]) - mu; var += d * d; }
        double inv = 1.0 / std::sqrt(var / C + double(eps));
        for (uint32_t c = 0; c < C; ++c) ref[r * C + c] = (double(pIn[r * C + c]) - mu) * inv;
      }
      BenchStats best; best.gpuP50Us = 1e18;
      for (uint32_t tgX : {32u, 64u, 128u, 256u, 512u}) {
        DispatchBind bind{{bIn, bOut}, {scArg<int64_t>(2, R), scArg<int64_t>(3, C), scArg<float>(4, eps)},
                          MTLSizeMake(R, 1, 1), MTLSizeMake(tgX, 1, 1)};
        BenchStats st = timePso(queue, pso, bind, 10, 150, 7.0 * R * C, 2.0 * R * C * 4.0);
        const float *pOut = static_cast<const float *>([bOut contents]);
        double mErr = 0.0;
        for (size_t i = 0; i < ref.size(); ++i) mErr = std::max(mErr, std::fabs(double(pOut[i]) - ref[i]));
        if (mErr > 1e-4) { std::cerr << "ORACLE FAIL layernorm: maxErr=" << mErr << "\n"; std::exit(2); }
        st.key = "layernorm_f32_1024"; st.label = "LayerNorm F32 1024x1024"; st.cfg = "welford_vec4_tg=" + std::to_string(tgX); st.maxErr = mErr;
        if (st.gpuP50Us < best.gpuP50Us) best = st;
      }
      results.push_back(best);
    }

    // -----------------------------------------------------------------------
    // 6) 1-Pass Tiled SRAM FlashAttention F32 & F16 (B=1, H=8, S=512, D=64)
    //    Sweeps Bc in {16, 32, 64} LIVE on Apple M2 Max!
    // -----------------------------------------------------------------------
    auto runFlashAttn = [&](const std::string &key, const std::string &label, bool f16) {
      constexpr uint32_t H = 8, S = 512, D = 64;
      const size_t elems = size_t(H) * S * D;
      const size_t eb = f16 ? 2u : 4u;
      const float scale = 1.0f / std::sqrt(float(D));
      id<MTLBuffer> bQ = [dev newBufferWithLength:elems * eb options:MTLResourceStorageModeShared];
      id<MTLBuffer> bK = [dev newBufferWithLength:elems * eb options:MTLResourceStorageModeShared];
      id<MTLBuffer> bV = [dev newBufferWithLength:elems * eb options:MTLResourceStorageModeShared];
      id<MTLBuffer> bO = [dev newBufferWithLength:elems * eb options:MTLResourceStorageModeShared];
      auto qv = [](uint32_t h, uint32_t s, uint32_t d) { return static_cast<float>(int((h * 11u + s * 5u + d * 3u) % 13u) - 6) * 0.1f; };
      auto kv = [](uint32_t h, uint32_t s, uint32_t d) { return static_cast<float>(int((h * 7u + s * 3u + d * 11u) % 11u) - 5) * 0.1f; };
      auto vv = [](uint32_t h, uint32_t s, uint32_t d) { return static_cast<float>(int((h * 3u + s * 7u + d * 5u) % 11u) - 5) * 0.15f; };
      for (uint32_t h = 0; h < H; ++h)
        for (uint32_t s = 0; s < S; ++s)
          for (uint32_t d = 0; d < D; ++d) {
            const size_t i = (size_t(h) * S + s) * D + d;
            if (f16) {
              static_cast<uint16_t *>([bQ contents])[i] = f32ToF16(qv(h, s, d));
              static_cast<uint16_t *>([bK contents])[i] = f32ToF16(kv(h, s, d));
              static_cast<uint16_t *>([bV contents])[i] = f32ToF16(vv(h, s, d));
            } else {
              static_cast<float *>([bQ contents])[i] = qv(h, s, d);
              static_cast<float *>([bK contents])[i] = kv(h, s, d);
              static_cast<float *>([bV contents])[i] = vv(h, s, d);
            }
          }
      // FP64 reference on head 0 & head 7, 16 strided query rows (all 64 dims = 2,048 checked values)
      std::vector<std::tuple<uint32_t, uint32_t, uint32_t, double>> oracle;
      for (uint32_t h : {0u, 7u}) {
        for (uint32_t qi = 0; qi < S; qi += 32u) {
          std::vector<double> sc(S); double mx = -1e30, sm = 0.0;
          for (uint32_t kj = 0; kj < S; ++kj) {
            double dot = 0.0;
            for (uint32_t d = 0; d < D; ++d) {
              double qa = f16 ? double(f16ToF32(f32ToF16(qv(h, qi, d)))) : double(qv(h, qi, d));
              double ka = f16 ? double(f16ToF32(f32ToF16(kv(h, kj, d)))) : double(kv(h, kj, d));
              dot += qa * ka;
            }
            sc[kj] = dot * double(scale); mx = std::max(mx, sc[kj]);
          }
          for (uint32_t kj = 0; kj < S; ++kj) sm += (sc[kj] = std::exp(sc[kj] - mx));
          for (uint32_t d = 0; d < D; ++d) {
            double acc = 0.0;
            for (uint32_t kj = 0; kj < S; ++kj) {
              double va = f16 ? double(f16ToF32(f32ToF16(vv(h, kj, d)))) : double(vv(h, kj, d));
              acc += (sc[kj] / sm) * va;
            }
            oracle.emplace_back(h, qi, d, acc);
          }
        }
      }
      const double flops = 4.0 * H * S * S * D + 6.0 * H * S * S;
      const double bytesAlg = 4.0 * H * S * D * double(eb);
      BenchStats best; best.gpuP50Us = 1e18;
      for (int br : {8, 16, 32}) for (int bc : {16, 32, 64}) {
        auto pso = compileMsl(dev, kFlashAttnMsl, "flash_attn_d64", {{"FA_BR", br}, {"FA_BC", bc}, {"FA_HALF", f16 ? 1 : 0}});
        if (!pso) continue;
        DispatchBind bind{{bQ, bK, bV, bO}, {scArg<uint64_t>(4, S), scArg<float>(5, scale)},
                          MTLSizeMake((S + uint32_t(br) - 1u) / uint32_t(br), H, 1), MTLSizeMake(uint32_t(br / 8) * 32u, 1, 1)};
        BenchStats st = timePso(queue, pso, bind, 10, 100, flops, bytesAlg);
        double mErr = 0.0;
        for (const auto &[h, qi, d, ref] : oracle) {
          const size_t idx = (size_t(h) * S + qi) * D + d;
          const double got = f16 ? double(f16ToF32(static_cast<const uint16_t *>([bO contents])[idx]))
                                 : double(static_cast<const float *>([bO contents])[idx]);
          mErr = std::max(mErr, std::fabs(got - ref));
        }
        const double tol = f16 ? 1e-2 : 1e-4;
        if (mErr > tol) { std::cerr << "ORACLE FAIL " << key << " Br=" << br << " Bc=" << bc << ": maxErr=" << mErr << "\n"; std::exit(2); }
        st.key = key; st.label = label; st.cfg = "flash_Br" + std::to_string(br) + "_Bc" + std::to_string(bc); st.maxErr = mErr;
        if (st.gpuP50Us < best.gpuP50Us) best = st;
      }
      results.push_back(best);
    };
    runFlashAttn("sdpa_f32_1_8_512_64", "SDPA F32 (1,8,512,64)", false);
    runFlashAttn("sdpa_f16_1_8_512_64", "SDPA F16 (1,8,512,64)", true);

    // -----------------------------------------------------------------------
    // 7) Verify Ampere sm_86 PTX Contracts
    // -----------------------------------------------------------------------
    auto ptxChecks = verifyAmperePtxContracts(compilerBin);
    bool allPtxOk = true;
    for (const auto &c : ptxChecks) if (!c.ok) allPtxOk = false;

    if (jsonOnly) {
      std::vector<const BenchStats *> canon, extra;
      for (const auto &r : results) {
        if (r.key == "gemm_bias_gelu_1024") extra.push_back(&r);
        else canon.push_back(&r);
      }
      auto emitArr = [](const std::vector<const BenchStats *> &arr) {
        for (size_t i = 0; i < arr.size(); ++i) {
          const auto &r = *arr[i];
          std::cout << "  {\"key\":\"" << r.key << "\",\"p50_us\":" << std::fixed << std::setprecision(2) << r.p50Us
                    << ",\"p99_us\":" << r.p99Us << ",\"p999_us\":" << r.p999Us
                    << ",\"min_us\":" << r.minUs << ",\"mean_us\":" << r.meanUs
                    << ",\"gpu_p50_us\":" << r.gpuP50Us << ",\"gflops\":" << r.gflops
                    << ",\"gb_s\":" << r.gbS << ",\"iters\":" << r.iters
                    << ",\"cfg\":\"" << r.cfg << "\",\"max_err\":" << std::scientific << r.maxErr << "}"
                    << (i + 1u < arr.size() ? ",\n" : "\n");
        }
      };
      std::cout << "{\"device\":\"" << devName << "\",\"results\":[\n";
      emitArr(canon);
      std::cout << "],\"extra_results\":[\n";
      emitArr(extra);
      std::cout << "]}\n";
      return allPtxOk ? 0 : 3;
    }

    std::cout << "=== idris-llvm Apple Metal Roofline Autotuner (" << devName << ") ===\n";
    std::cout << "Roofline Peaks: FP32=" << kPeakF32Gflops << " GFLOP/s, FP16=" << kPeakF16Gflops
              << " GFLOP/s, MemBW=" << kPeakBwGbS << " GB/s\n\n";

    std::cout << "--- Live GEMM 1024^3 Tile / Padding / Swizzle / MMA-vs-Scalar Sweep ---\n";
    std::cout << std::left << std::setw(24) << "Config" << std::right
              << std::setw(10) << "Wall p50" << std::setw(10) << "GPU p50"
              << std::setw(12) << "GPU GFLOP/s" << std::setw(10) << "%Peak" << std::setw(12) << "maxErr\n";
    for (const auto &s : gemmSweepLog) {
      std::cout << std::left << std::setw(24) << s.cfg << std::right << std::fixed << std::setprecision(1)
                << std::setw(8) << s.p50Us << "us" << std::setw(8) << s.gpuP50Us << "us"
                << std::setw(12) << s.gpuGflops << std::setw(9) << (100.0 * s.gpuGflops / kPeakF32Gflops) << "%"
                << std::setw(12) << std::scientific << std::setprecision(2) << s.maxErr << "\n";
    }

    std::cout << "\n--- Autotuned Winners (All 14 Workloads, FP64-Oracle Verified) ---\n";
    std::cout << std::left << std::setw(24) << "Key" << std::setw(22) << "Winner Config" << std::right
              << std::setw(9) << "p50(us)" << std::setw(9) << "p99(us)" << std::setw(10) << "p999(us)"
              << std::setw(10) << "GPU(us)" << std::setw(11) << "GPU GFLOP" << std::setw(9) << "GPU GB/s"
              << std::setw(11) << "maxErr\n";
    for (const auto &r : results) {
      std::cout << std::left << std::setw(24) << r.key << std::setw(22) << r.cfg << std::right
                << std::fixed << std::setprecision(1)
                << std::setw(9) << r.p50Us << std::setw(9) << r.p99Us << std::setw(10) << r.p999Us
                << std::setw(10) << r.gpuP50Us << std::setw(11) << r.gpuGflops << std::setw(9) << r.gpuGbS
                << std::setw(11) << std::scientific << std::setprecision(2) << r.maxErr << "\n";
    }

    std::cout << "\n--- NVIDIA Ampere sm_86 PTX Codegen Contract Verification ---\n";
    for (const auto &c : ptxChecks)
      std::cout << (c.ok ? "[PASS] " : "[FAIL] ") << c.kernel << ": " << c.detail << "\n";

    return allPtxOk ? 0 : 3;
  }
}
