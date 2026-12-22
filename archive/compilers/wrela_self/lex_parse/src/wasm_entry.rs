//! Standalone zero-import DetWasm entry point for Stage 5 `part lex_parse`.
//!
//! Exports ONLY the 4 locked symbols (Lock 2 §4.2 + §5.1):
//! - `memory` (min >= 16 pages, max 4096 pages)
//! - `part_abi_version() -> i32` (returns `5`)
//! - `part_alloc(len: i32) -> i32` (8-byte-aligned offset, or `0` on OOM)
//! - `part_step(in_ptr: i32, in_len: i32, out_ptr: i32, out_cap: i32) -> i32`
//!
//! Compiled by `build.rs` with `rustc --target wasm32-unknown-unknown --crate-type cdylib`
//! and canonicalized per Lock 2 §7.4 (zero imports, zero custom sections, zero floats).

#![no_std]
#![allow(dead_code)]

extern crate alloc;

use alloc::alloc::{GlobalAlloc, Layout};
use core::arch::wasm32;
use core::panic::PanicInfo;
use core::sync::atomic::{AtomicUsize, Ordering};

#[path = "core_no_std/mod.rs"]
mod core_no_std;

const PAGE_SIZE: usize = 65_536;
const MAX_MEM_BYTES: usize = 4096 * PAGE_SIZE;
const MAX_FRAME_BYTES: usize = 16 * 1024 * 1024;

// Dedicated bump regions grown strictly on demand via `memory.grow`:
// - IO arena: [IO_BASE .. SCRATCH_BASE) (7.5 MiB, used by `part_alloc`)
// - Scratch heap: [SCRATCH_BASE .. MAX_MEM_BYTES) (reset after every `part_step`)
const IO_BASE: usize = 512 * 1024; // 512 KiB (above stack + static rodata/data)
const SCRATCH_BASE: usize = 8 * 1024 * 1024; // 8 MiB

static IO_CURSOR: AtomicUsize = AtomicUsize::new(IO_BASE);
static SCRATCH_CURSOR: AtomicUsize = AtomicUsize::new(SCRATCH_BASE);

fn ensure_memory(end: usize) -> bool {
    if end > MAX_MEM_BYTES {
        return false;
    }
    let cur_pages = wasm32::memory_size(0);
    let cur_bytes = cur_pages.saturating_mul(PAGE_SIZE);
    if end <= cur_bytes {
        return true;
    }
    let need_pages = end.div_ceil(PAGE_SIZE) - cur_pages;
    wasm32::memory_grow(0, need_pages) != usize::MAX
}

struct ResettableBumpAlloc;

unsafe impl GlobalAlloc for ResettableBumpAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let align = layout.align().max(8);
        let size = layout.size();
        let cur = SCRATCH_CURSOR.load(Ordering::Relaxed);
        let aligned = (cur + (align - 1)) & !(align - 1);
        let next = match aligned.checked_add(size) {
            Some(n) => n,
            None => return core::ptr::null_mut(),
        };
        if !ensure_memory(next) {
            return core::ptr::null_mut();
        }
        SCRATCH_CURSOR.store(next, Ordering::Relaxed);
        aligned as *mut u8
    }

    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {
        // Reclaimed deterministically at the end of every `part_step`.
    }
}

#[global_allocator]
static ALLOC: ResettableBumpAlloc = ResettableBumpAlloc;

#[panic_handler]
fn panic(_info: &PanicInfo<'_>) -> ! {
    wasm32::unreachable()
}

#[no_mangle]
pub extern "C" fn part_abi_version() -> i32 {
    5
}

#[no_mangle]
pub extern "C" fn part_alloc(len: i32) -> i32 {
    if len <= 0 || (len as usize) > MAX_FRAME_BYTES + 64 {
        return 0;
    }
    let cur = IO_CURSOR.load(Ordering::Relaxed);
    let aligned = (cur + 7) & !7;
    let next = match aligned.checked_add(len as usize) {
        Some(n) if n <= SCRATCH_BASE => n,
        _ => return 0,
    };
    if !ensure_memory(next) {
        return 0;
    }
    IO_CURSOR.store(next, Ordering::Relaxed);
    aligned as i32
}

#[no_mangle]
pub extern "C" fn part_step(in_ptr: i32, in_len: i32, out_ptr: i32, out_cap: i32) -> i32 {
    if in_ptr <= 0 || in_len < 0 || out_ptr <= 0 || out_cap < 0 {
        return -1;
    }
    let ip = in_ptr as usize;
    let il = in_len as usize;
    let op = out_ptr as usize;
    let oc = out_cap as usize;
    let cur_bytes = wasm32::memory_size(0).saturating_mul(PAGE_SIZE);
    if ip.saturating_add(il) > cur_bytes || op.saturating_add(oc) > cur_bytes {
        return -1;
    }

    // Reset scratch heap at start and end of every step (pure stateless part).
    SCRATCH_CURSOR.store(SCRATCH_BASE, Ordering::Relaxed);

    let input = unsafe { core::slice::from_raw_parts(ip as *const u8, il) };
    let rc = match core_no_std::protocol::dispatch_lp5r(input) {
        Ok(resp) => {
            if resp.len() > oc {
                -2
            } else {
                let dst = unsafe { core::slice::from_raw_parts_mut(op as *mut u8, resp.len()) };
                dst.copy_from_slice(&resp);
                resp.len() as i32
            }
        }
        Err(code) => code,
    };

    SCRATCH_CURSOR.store(SCRATCH_BASE, Ordering::Relaxed);
    // Reset input arena slot if it was allocated after the persistent output buffer.
    if ip >= op.saturating_add(oc) {
        IO_CURSOR.store(ip, Ordering::Relaxed);
    }
    rc
}
