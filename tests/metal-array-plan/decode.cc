// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Exhaust framing and profile keys against the actual production decoder.
// The test deliberately vouches for semantic mutations after re-hashing them.
#include "Ml/MetalSession.h"
#include <cassert>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iterator>

extern "C" void idris_rt_chez_kt128_init(unsigned char*, size_t, int64_t);
extern "C" void idris_rt_chez_kt128_update(unsigned char*, size_t, const unsigned char*, size_t, int64_t, int64_t);
extern "C" void idris_rt_chez_kt128_finalize(unsigned char*, size_t, unsigned char*, size_t);

static std::string authorize(std::string& bytes) {
  alignas(8) unsigned char state[512], digest[32];
  idris_rt_chez_kt128_init(state,sizeof state,0);
  const auto* data = reinterpret_cast<const unsigned char*>(bytes.data());
  idris_rt_chez_kt128_update(state,sizeof state,data,bytes.size(),0,144);
  idris_rt_chez_kt128_update(state,sizeof state,data,bytes.size(),176,static_cast<int64_t>(bytes.size()-176));
  idris_rt_chez_kt128_finalize(state,sizeof state,digest,sizeof digest);
  std::memcpy(bytes.data()+144,digest,32);
  std::string hex;
  for (unsigned b : digest) {
    char pair[3]{};
    std::snprintf(pair,sizeof pair,"%02x",b);
    hex += pair;
  }
  return hex;
}

static std::string fixture(const char* file) {
  std::ifstream s(file,std::ios::binary);
  return {std::istreambuf_iterator<char>(s),{}};
}

int main(int argc,char** argv) {
  using namespace idris::ml;
  assert(argc==2);
  size_t prefixes = 0, sections = 0;
  for (auto name : {"two.gpup","dag.gpup","empty.gpup"}) {
    auto bytes = fixture(name);
    auto key = authorize(bytes);
    const auto plan = ValidatedPlan::decode(bytes,key,".");
    assert(plan);
    for (size_t n = 0; n < bytes.size(); ++n) {
      assert(!ValidatedPlan::decode(std::string_view(bytes).substr(0,n),key,"."));
      ++prefixes;
    }
    // Reframe every section prefix so the envelope and the digest pass.
    // The failing check must be deeper than a top-level length comparison.
    size_t off = 176;
    for (size_t descriptor = 16; descriptor < 56; descriptor += 8) {
      uint64_t len;
      std::memcpy(&len,bytes.data()+descriptor,8);
      for (uint64_t n = 0; n < len; ++n) {
        auto partial = bytes.substr(0,off+n) + bytes.substr(off+len);
        const uint64_t total = partial.size();
        std::memcpy(partial.data()+8,&total,8);
        std::memcpy(partial.data()+descriptor,&n,8);
        assert(!ValidatedPlan::decode(partial,authorize(partial),"."));
        ++sections;
      }
      off += len;
    }
    assert(off == bytes.size());
    for (auto field : {4,6,8,16,24,32,40,48,58,59,60,64,72}) {
      auto mutation = bytes;
      mutation[static_cast<size_t>(field)] ^= 0x40;
      assert(!ValidatedPlan::decode(mutation,authorize(mutation),"."));
    }
    for (auto offset : {80,112}) {
      auto mutation = bytes;
      std::memset(mutation.data()+offset,0,32);
      assert(!ValidatedPlan::decode(mutation,authorize(mutation),"."));
    }
    auto bomb = bytes;
    std::memset(bomb.data()+176,255,4);
    assert(!ValidatedPlan::decode(bomb,authorize(bomb),"."));
    if (plan->kernels().empty()) continue;
    const auto& program = plan->program(plan->kernels().front());
    constexpr std::string_view prefix = "#pragma clang fp contract(off)\n";
    assert(program.source.starts_with(prefix));
    if (std::string_view(name)=="two.gpup") assert(program.digest==argv[1]);
    const auto emitted = std::string_view(program.source).substr(prefix.size());
    const auto at = bytes.find(emitted);
    assert(at != std::string::npos);
    bytes[at] ^= 1;
    assert(!ValidatedPlan::decode(bytes,authorize(bytes),"."));
    assert(bytes[at] != emitted.front());
  }

  constexpr int family[] = {16,-1,21,22,-1,26,27,28}; // -1: a retired profile
  constexpr int language[] = {1,1,2,3,3,1,1,4};
  auto empty = fixture("empty.gpup");
  for (int p=0; p<8; ++p) {
    empty[57] = static_cast<char>(p+1);
    empty[58] = static_cast<char>(language[p]);
    for (int key=0; key<256; ++key) {
      empty[56] = static_cast<char>(key);
      assert(ValidatedPlan::decode(empty,authorize(empty),".").has_value() == (key==family[p]));
    }
  }
  auto image = fixture("weights.gpup"), key = authorize(image), saved = fixture("weights.st");
  auto plan = ValidatedPlan::decode(image,key,".");
  assert(plan);
  std::ofstream("weights.st",std::ios::binary) << fixture("other.st");
  assert(!ValidatedPlan::decode(image,key,"."));
  auto session = MetalSession::create(std::move(*plan));
  assert(session);
  auto x = fixture("in0"), bias = fixture("bias"), exact = fixture("exact");
  std::array<uint8_t,32> output{};
  auto span = [](auto& s){ return std::span(reinterpret_cast<uint8_t*>(s.data()),s.size()); };
  CallInputs call;
  call.extents.values = {4};
  call.caller_inputs = {{0,span(x)},{1,span(bias)}};
  for (auto other : {span(x),span(output).subspan(1,16)}) {
    call.caller_outputs = {{5,span(output).first(16)},{6,other}};
    auto conflict = session->execute(call);
    assert(!conflict && conflict.error().why==ErrorRule::BindingConflict && !session->cachedPipelineCount());
  }
  call.caller_outputs.back().dst = span(output).last(16);
  for (auto warm : {false,true}) {
    output.fill(0);
    auto result = session->execute(call);
    assert(result && exact.size()==16 && !std::memcmp(output.data(),exact.data(),16));
    assert(session->pipelineInfo(0)->cache_key.code_digest==argv[1]);
    if (warm) assert(!result->weight_bytes_transferred && !result->compilations_made && !result->allocations_made);
  }
  std::ofstream("weights.st",std::ios::binary) << saved;
  assert(ValidatedPlan::decode(image,key,"."));
  std::printf("GPUP decoder: %zu truncations, %zu resealed section cuts, 2048 family/profile pairs, binding, snapshot and code controls passed\n",prefixes,sections);
}
