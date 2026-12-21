use holw_sdk::detwasm::{parse_det_wasm, ParseError};

const SEC_TYPE: u8 = 1;
const SEC_FUNCTION: u8 = 3;
const SEC_MEMORY: u8 = 5;
const SEC_EXPORT: u8 = 7;
const SEC_CODE: u8 = 10;
const SEC_DATA: u8 = 11;
const WASM_HEADER: [u8; 8] = *b"\0asm\x01\0\0\0";

pub struct WasmMemBuilder {
    export_name: String,
    param_count: u32,
    has_result: bool,
    extra_i32_locals: u32,
    mem_min: u32,
    mem_max: Option<u32>,
    export_memory: bool,
    data_segments: Vec<(u32, Vec<u8>)>,
    body: Vec<u8>,
}

impl WasmMemBuilder {
    pub fn new(export_name: &str, param_count: u32, mem_min: u32, mem_max: Option<u32>) -> Self {
        Self {
            export_name: export_name.to_owned(),
            param_count,
            has_result: true,
            extra_i32_locals: 0,
            mem_min,
            mem_max,
            export_memory: true,
            data_segments: Vec::new(),
            body: Vec::with_capacity(256),
        }
    }

    pub fn local_i32s(&mut self, count: u32) -> &mut Self {
        self.extra_i32_locals = count;
        self
    }

    pub fn data_segment(&mut self, offset: u32, bytes: Vec<u8>) -> &mut Self {
        self.data_segments.push((offset, bytes));
        self
    }

    pub fn unreachable(&mut self) -> &mut Self {
        self.body.push(0x00);
        self
    }

    pub fn nop(&mut self) -> &mut Self {
        self.body.push(0x01);
        self
    }

    pub fn block_void(&mut self) -> &mut Self {
        self.body.extend_from_slice(&[0x02, 0x40]);
        self
    }

    pub fn block_i32(&mut self) -> &mut Self {
        self.body.extend_from_slice(&[0x02, 0x7f]);
        self
    }

    pub fn loop_void(&mut self) -> &mut Self {
        self.body.extend_from_slice(&[0x03, 0x40]);
        self
    }

    pub fn if_void(&mut self) -> &mut Self {
        self.body.extend_from_slice(&[0x04, 0x40]);
        self
    }

    pub fn if_i32(&mut self) -> &mut Self {
        self.body.extend_from_slice(&[0x04, 0x7f]);
        self
    }

    pub fn else_(&mut self) -> &mut Self {
        self.body.push(0x05);
        self
    }

    pub fn end(&mut self) -> &mut Self {
        self.body.push(0x0b);
        self
    }

    pub fn br(&mut self, depth: u32) -> &mut Self {
        self.body.push(0x0c);
        write_u32_leb(&mut self.body, depth);
        self
    }

    pub fn br_if(&mut self, depth: u32) -> &mut Self {
        self.body.push(0x0d);
        write_u32_leb(&mut self.body, depth);
        self
    }

    pub fn ret(&mut self) -> &mut Self {
        self.body.push(0x0f);
        self
    }

    pub fn drop_val(&mut self) -> &mut Self {
        self.body.push(0x1a);
        self
    }

    pub fn select(&mut self) -> &mut Self {
        self.body.push(0x1b);
        self
    }

    pub fn local_get(&mut self, idx: u32) -> &mut Self {
        self.body.push(0x20);
        write_u32_leb(&mut self.body, idx);
        self
    }

    pub fn local_set(&mut self, idx: u32) -> &mut Self {
        self.body.push(0x21);
        write_u32_leb(&mut self.body, idx);
        self
    }

    pub fn local_tee(&mut self, idx: u32) -> &mut Self {
        self.body.push(0x22);
        write_u32_leb(&mut self.body, idx);
        self
    }

    pub fn i32_load(&mut self, align: u32, offset: u32) -> &mut Self {
        self.body.push(0x28);
        write_u32_leb(&mut self.body, align);
        write_u32_leb(&mut self.body, offset);
        self
    }

    pub fn i32_load8_s(&mut self, offset: u32) -> &mut Self {
        self.body.push(0x2c);
        write_u32_leb(&mut self.body, 0);
        write_u32_leb(&mut self.body, offset);
        self
    }

    pub fn i32_load8_u(&mut self, offset: u32) -> &mut Self {
        self.body.push(0x2d);
        write_u32_leb(&mut self.body, 0);
        write_u32_leb(&mut self.body, offset);
        self
    }

    pub fn i32_load16_s(&mut self, align: u32, offset: u32) -> &mut Self {
        self.body.push(0x2e);
        write_u32_leb(&mut self.body, align);
        write_u32_leb(&mut self.body, offset);
        self
    }

    pub fn i32_load16_u(&mut self, align: u32, offset: u32) -> &mut Self {
        self.body.push(0x2f);
        write_u32_leb(&mut self.body, align);
        write_u32_leb(&mut self.body, offset);
        self
    }

    pub fn i32_store(&mut self, align: u32, offset: u32) -> &mut Self {
        self.body.push(0x36);
        write_u32_leb(&mut self.body, align);
        write_u32_leb(&mut self.body, offset);
        self
    }

    pub fn i32_store8(&mut self, offset: u32) -> &mut Self {
        self.body.push(0x3a);
        write_u32_leb(&mut self.body, 0);
        write_u32_leb(&mut self.body, offset);
        self
    }

    pub fn i32_store16(&mut self, align: u32, offset: u32) -> &mut Self {
        self.body.push(0x3b);
        write_u32_leb(&mut self.body, align);
        write_u32_leb(&mut self.body, offset);
        self
    }

    pub fn memory_size(&mut self) -> &mut Self {
        self.body.extend_from_slice(&[0x3f, 0x00]);
        self
    }

    pub fn memory_grow(&mut self) -> &mut Self {
        self.body.extend_from_slice(&[0x40, 0x00]);
        self
    }

    pub fn memory_copy(&mut self) -> &mut Self {
        self.body.extend_from_slice(&[0xfc, 0x0a, 0x00, 0x00]);
        self
    }

    pub fn memory_fill(&mut self) -> &mut Self {
        self.body.extend_from_slice(&[0xfc, 0x0b, 0x00]);
        self
    }

    pub fn i32_const(&mut self, val: i32) -> &mut Self {
        self.body.push(0x41);
        write_i32_leb(&mut self.body, val);
        self
    }

    pub fn i32_eqz(&mut self) -> &mut Self {
        self.body.push(0x45);
        self
    }

    pub fn i32_eq(&mut self) -> &mut Self {
        self.body.push(0x46);
        self
    }

    pub fn i32_ne(&mut self) -> &mut Self {
        self.body.push(0x47);
        self
    }

    pub fn i32_lt_s(&mut self) -> &mut Self {
        self.body.push(0x48);
        self
    }

    pub fn i32_lt_u(&mut self) -> &mut Self {
        self.body.push(0x49);
        self
    }

    pub fn i32_gt_s(&mut self) -> &mut Self {
        self.body.push(0x4a);
        self
    }

    pub fn i32_gt_u(&mut self) -> &mut Self {
        self.body.push(0x4b);
        self
    }

    pub fn i32_le_s(&mut self) -> &mut Self {
        self.body.push(0x4c);
        self
    }

    pub fn i32_le_u(&mut self) -> &mut Self {
        self.body.push(0x4d);
        self
    }

    pub fn i32_ge_s(&mut self) -> &mut Self {
        self.body.push(0x4e);
        self
    }

    pub fn i32_ge_u(&mut self) -> &mut Self {
        self.body.push(0x4f);
        self
    }

    pub fn i32_add(&mut self) -> &mut Self {
        self.body.push(0x6a);
        self
    }

    pub fn i32_sub(&mut self) -> &mut Self {
        self.body.push(0x6b);
        self
    }

    pub fn i32_mul(&mut self) -> &mut Self {
        self.body.push(0x6c);
        self
    }

    pub fn i32_div_s(&mut self) -> &mut Self {
        self.body.push(0x6d);
        self
    }

    pub fn i32_div_u(&mut self) -> &mut Self {
        self.body.push(0x6e);
        self
    }

    pub fn i32_rem_s(&mut self) -> &mut Self {
        self.body.push(0x6f);
        self
    }

    pub fn i32_rem_u(&mut self) -> &mut Self {
        self.body.push(0x70);
        self
    }

    pub fn i32_and(&mut self) -> &mut Self {
        self.body.push(0x71);
        self
    }

    pub fn i32_or(&mut self) -> &mut Self {
        self.body.push(0x72);
        self
    }

    pub fn i32_xor(&mut self) -> &mut Self {
        self.body.push(0x73);
        self
    }

    pub fn i32_shl(&mut self) -> &mut Self {
        self.body.push(0x74);
        self
    }

    pub fn i32_shr_s(&mut self) -> &mut Self {
        self.body.push(0x75);
        self
    }

    pub fn i32_shr_u(&mut self) -> &mut Self {
        self.body.push(0x76);
        self
    }

    pub fn finish(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.body.len() + 96);
        out.extend_from_slice(&WASM_HEADER);

        let mut type_sec = vec![0x01, 0x60];
        write_u32_leb(&mut type_sec, self.param_count);
        type_sec.extend(std::iter::repeat_n(0x7f, self.param_count as usize));
        if self.has_result {
            type_sec.extend_from_slice(&[0x01, 0x7f]);
        } else {
            type_sec.push(0x00);
        }
        write_section(&mut out, SEC_TYPE, &type_sec);

        write_section(&mut out, SEC_FUNCTION, &[0x01, 0x00]);

        let mut mem_sec = vec![0x01];
        match self.mem_max {
            None => {
                mem_sec.push(0x00);
                write_u32_leb(&mut mem_sec, self.mem_min);
            }
            Some(mx) => {
                mem_sec.push(0x01);
                write_u32_leb(&mut mem_sec, self.mem_min);
                write_u32_leb(&mut mem_sec, mx);
            }
        }
        write_section(&mut out, SEC_MEMORY, &mem_sec);

        let mut exp = Vec::new();
        write_u32_leb(&mut exp, if self.export_memory { 2 } else { 1 });
        write_u32_leb(&mut exp, self.export_name.len() as u32);
        exp.extend_from_slice(self.export_name.as_bytes());
        exp.push(0x00);
        write_u32_leb(&mut exp, 0);
        if self.export_memory {
            write_u32_leb(&mut exp, 6);
            exp.extend_from_slice(b"memory");
            exp.push(0x02);
            write_u32_leb(&mut exp, 0);
        }
        write_section(&mut out, SEC_EXPORT, &exp);

        let mut func_body = Vec::with_capacity(self.body.len() + 8);
        if self.extra_i32_locals == 0 {
            write_u32_leb(&mut func_body, 0);
        } else {
            write_u32_leb(&mut func_body, 1);
            write_u32_leb(&mut func_body, self.extra_i32_locals);
            func_body.push(0x7f);
        }
        func_body.extend_from_slice(&self.body);
        func_body.push(0x0b);

        let mut code = Vec::with_capacity(func_body.len() + 6);
        write_u32_leb(&mut code, 1);
        write_u32_leb(&mut code, func_body.len() as u32);
        code.extend_from_slice(&func_body);
        write_section(&mut out, SEC_CODE, &code);

        if !self.data_segments.is_empty() {
            let mut data = Vec::new();
            write_u32_leb(&mut data, self.data_segments.len() as u32);
            for (offset, seg) in &self.data_segments {
                write_u32_leb(&mut data, 0);
                data.push(0x41);
                write_i32_leb(&mut data, *offset as i32);
                data.push(0x0b);
                write_u32_leb(&mut data, seg.len() as u32);
                data.extend_from_slice(seg);
            }
            write_section(&mut out, SEC_DATA, &data);
        }

        out
    }

    pub fn finish_mem_verified(&self) -> Result<Vec<u8>, ParseError> {
        let bytes = self.finish();
        parse_det_wasm(&bytes)?;
        Ok(bytes)
    }
}

fn write_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    write_u32_leb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn write_u32_leb(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let byte = (v & 0x7f) as u8;
        v >>= 7;
        if v == 0 {
            out.push(byte);
            break;
        }
        out.push(byte | 0x80);
    }
}

fn write_i32_leb(out: &mut Vec<u8>, val: i32) {
    let mut v = i64::from(val);
    loop {
        let mut byte = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (byte & 0x40) == 0) || (v == -1 && (byte & 0x40) != 0);
        if !done {
            byte |= 0x80;
        }
        out.push(byte);
        if done {
            break;
        }
    }
}
