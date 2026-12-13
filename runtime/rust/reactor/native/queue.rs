// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

//! Slots never move. Separate links let a slot be live, runnable and
//! addressable by remote wakers at the same time.

use crate::{Slot, idris_rt_allocate, idris_rt_release};
use core::ptr;

pub(super) const LIVE: usize = 0;
pub(super) const READY: usize = 1;
pub(super) const ROUTE: usize = 2;

#[derive(Clone, Copy)]
pub(super) struct Links {
    prev: *mut Slot,
    pub(super) next: *mut Slot,
}

impl Links {
    pub(super) const EMPTY: Self = Self { prev: ptr::null_mut(), next: ptr::null_mut() };
}

pub(super) struct Ring<const L: usize> {
    pub(super) head: *mut Slot,
    pub(super) len: usize,
}

impl<const L: usize> Ring<L> {
    pub(super) const EMPTY: Self = Self { head: ptr::null_mut(), len: 0 };

    pub(super) fn find(&self, key: u64) -> Option<*mut Slot> {
        unsafe {
            let mut slot = self.head;
            for _ in 0..self.len {
                if (*slot).key == key {
                    return Some(slot);
                }
                slot = (*slot).links[L].next;
            }
            None
        }
    }

    pub(super) fn push(&mut self, slot: *mut Slot) {
        unsafe {
            if !(*slot).links[L].next.is_null() {
                return;
            }
            if self.head.is_null() {
                self.head = slot;
                (*slot).links[L] = Links { prev: slot, next: slot };
            } else {
                let prev = (*self.head).links[L].prev;
                (*slot).links[L] = Links { prev, next: self.head };
                (*prev).links[L].next = slot;
                (*self.head).links[L].prev = slot;
            }
            self.len += 1;
        }
    }

    pub(super) fn remove(&mut self, slot: *mut Slot) {
        unsafe {
            let Links { prev, next } = (*slot).links[L];
            if next.is_null() {
                return;
            }
            if self.head == slot {
                self.head = if next == slot { ptr::null_mut() } else { next };
            }
            (*prev).links[L].next = next;
            (*next).links[L].prev = prev;
            (*slot).links[L] = Links::EMPTY;
            self.len -= 1;
        }
    }
}

// Indexed heap. An early socket wake or cancellation unlinks its timer
// immediately, even if unrelated children keep the reactor alive forever.
pub(super) struct Timers {
    data: *mut *mut Slot,
    len: usize,
    capacity: usize,
}

impl Timers {
    pub(super) const EMPTY: Self = Self { data: ptr::null_mut(), len: 0, capacity: 0 };

    fn at(&self, i: usize) -> *mut Slot {
        unsafe { *self.data.add(i) }
    }

    fn place(&mut self, i: usize, slot: *mut Slot) {
        unsafe {
            self.data.add(i).write(slot);
            (*slot).index = i;
        }
    }

    fn earlier(&self, a: *mut Slot, b: *mut Slot) -> bool {
        unsafe { ((*a).at, (*a).key) < ((*b).at, (*b).key) }
    }

    fn balance(&mut self, mut i: usize, slot: *mut Slot) {
        while i != 0 {
            let parent = (i - 1) / 2;
            let old = self.at(parent);
            if !self.earlier(slot, old) {
                break;
            }
            self.place(i, old);
            i = parent;
        }
        while 2 * i + 1 < self.len {
            let mut child = 2 * i + 1;
            if child + 1 < self.len && self.earlier(self.at(child + 1), self.at(child)) {
                child += 1;
            }
            let old = self.at(child);
            if !self.earlier(old, slot) {
                break;
            }
            self.place(i, old);
            i = child;
        }
        self.place(i, slot);
    }

    pub(super) fn first(&self) -> Option<(u64, *mut Slot)> {
        if self.len == 0 {
            return None;
        }
        let slot = self.at(0);
        Some((unsafe { (*slot).at }, slot))
    }

    pub(super) fn arm(&mut self, slot: *mut Slot, at: u64) {
        unsafe {
            let mut i = (*slot).index;
            if i == usize::MAX {
                if self.len == self.capacity {
                    // The heap stores one pointer per live slot at most.
                    self.capacity = (2 * self.len).max(8);
                    let next = idris_rt_allocate(self.capacity * size_of::<*mut Slot>()).cast();
                    if self.len != 0 {
                        ptr::copy_nonoverlapping(self.data, next, self.len);
                        idris_rt_release(self.data.cast());
                    }
                    self.data = next;
                }
                i = self.len;
                self.len += 1;
            } else if at >= (*slot).at {
                return;
            }
            (*slot).at = at;
            self.balance(i, slot);
        }
    }

    pub(super) fn remove(&mut self, slot: *mut Slot) {
        unsafe {
            let i = (*slot).index;
            if i != usize::MAX {
                (*slot).index = usize::MAX;
                self.len -= 1;
                if i < self.len {
                    self.balance(i, self.at(self.len));
                }
            }
        }
    }

    pub(super) fn close(&mut self) {
        if !self.data.is_null() {
            unsafe { idris_rt_release(self.data.cast()) };
        }
        *self = Self::EMPTY;
    }
}
