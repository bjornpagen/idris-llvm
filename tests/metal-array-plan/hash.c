// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Independent test vectors use the borrowed-byte runtime hash. Read raw stdin.
#include <stdio.h>
#include <stdint.h>
#include <stdalign.h>
extern void idris_rt_chez_kt128_init(uint8_t*, size_t, int64_t);
extern void idris_rt_chez_kt128_update(uint8_t*, size_t, const uint8_t*, size_t, int64_t,int64_t);
extern void idris_rt_chez_kt128_finalize(uint8_t*, size_t, uint8_t*, size_t);
int main(void) {
  alignas(8) uint8_t s[512], b[8192], out[32];
  idris_rt_chez_kt128_init(s,sizeof s,0);
  for (size_t n; (n=fread(b,1,sizeof b,stdin)); )
    idris_rt_chez_kt128_update(s,sizeof s,b,n,0,(int64_t)n);
  if(ferror(stdin))return 1;
  idris_rt_chez_kt128_finalize(s,sizeof s,out,sizeof out);
  for(unsigned i=0;i<32;++i)printf("%02x",out[i]);
  puts("");return 0;
}
