// DetWasm persistent-instance engine adapter for wrela-shell (Lock 2 §4.1–§4.2).
use holw_sdk::detwasm::{DetWasmInstance, VmMemoryConfig, MAX_MEM_PAGES};

pub const MAX_FRAME_BYTES: usize = 16 * 1024 * 1024;
const STEP_FUEL: u64 = u64::MAX;

pub struct Engine {
    inst: DetWasmInstance,
    out_ptr: u32,
    out_cap: u32,
}

impl Engine {
    pub fn load(wasm: &[u8]) -> Result<Self, &'static str> {
        let cfg = VmMemoryConfig::with_max_pages(MAX_MEM_PAGES);
        let mut inst = DetWasmInstance::from_bytes(wasm, cfg).map_err(|_| "ENGINE_TRAP")?;
        if inst.memory_pages() == 0 || inst.call_i32_0("wrela_abi_version", STEP_FUEL) != Ok(5) {
            return Err("ENGINE_TRAP");
        }
        let (out_ptr, out_cap) = alloc_out_buf(&mut inst, 16 + MAX_FRAME_BYTES)?;
        Ok(Self { inst, out_ptr, out_cap })
    }

    pub fn step(&mut self, in_frame: &[u8]) -> Result<Vec<u8>, &'static str> {
        let in_len = i32::try_from(in_frame.len()).map_err(|_| "BAD_LEN")?;
        let in_ptr = self.inst.call_i32_1("wrela_alloc", in_len, STEP_FUEL).map_err(|_| "ENGINE_TRAP")?;
        if in_ptr <= 0 || (in_ptr as u32) & 7 != 0 {
            return Err("ENGINE_TRAP");
        }
        self.inst.memory_write(in_ptr as u32, in_frame).map_err(|_| "ENGINE_TRAP")?;
        let out_len = self
            .inst
            .call_i32_4("wrela_step", in_ptr, in_len, self.out_ptr as i32, self.out_cap as i32, STEP_FUEL)
            .map_err(|_| "ENGINE_TRAP")?;
        if out_len <= 0 || (out_len as u32) > self.out_cap {
            return Err("ENGINE_TRAP");
        }
        self.inst.memory_slice(self.out_ptr, out_len as u32).map(|s| s.to_vec()).map_err(|_| "ENGINE_TRAP")
    }
}

fn try_alloc(inst: &mut DetWasmInstance, cap: usize) -> Option<(u32, u32)> {
    let ptr = inst.call_i32_1("wrela_alloc", i32::try_from(cap).ok()?, STEP_FUEL).ok()?;
    if ptr <= 0 || (ptr as u32) & 7 != 0 {
        return None;
    }
    ((ptr as usize).checked_add(cap)? <= inst.memory_len()).then_some((ptr as u32, cap as u32))
}

fn alloc_out_buf(inst: &mut DetWasmInstance, desired: usize) -> Result<(u32, u32), &'static str> {
    if let Some(buf) = try_alloc(inst, desired) {
        return Ok(buf);
    }
    let half = (inst.memory_len() / 2) & !7usize;
    if half >= 64 {
        if let Some(buf) = try_alloc(inst, half.min(desired)) {
            return Ok(buf);
        }
    }
    Err("ENGINE_TRAP")
}
