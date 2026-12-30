// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Never linked. Require the reference reader to see all three retired calls.
extern void idris_rt_peak_enter(const void *, long);
extern void idris_rt_peak_held(long);
extern void idris_rt_peak_leave(void);

void account(void) {
  idris_rt_peak_enter(0, 16);
  idris_rt_peak_held(16);
  idris_rt_peak_leave();
}
