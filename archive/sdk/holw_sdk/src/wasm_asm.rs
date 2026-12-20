use holw_core::wasm::{parse_det_wasm, ParseError};

const SEC_TYPE: u8 = 1;
const SEC_FUNCTION: u8 = 3;
const SEC_EXPORT: u8 = 7;
const SEC_CODE: u8 = 10;
const WASM_HEADER: [u8; 8] = *b"\0asm\x01\0\0\0";

pub struct WasmBuilder {
    export_name: String,
    extra_i32_locals: u32,
    body: Vec<u8>,
    first_non_narrow_op: Option<u8>,
}

impl Default for WasmBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl WasmBuilder {
    pub fn new() -> Self {
        Self::with_export("check")
    }

    pub fn with_export(name: &str) -> Self {
        Self {
            export_name: name.to_owned(),
            extra_i32_locals: 0,
            body: Vec::with_capacity(64),
            first_non_narrow_op: None,
        }
    }

    fn mark_non_narrow(&mut self, op: u8) {
        if self.first_non_narrow_op.is_none() {
            self.first_non_narrow_op = Some(op);
        }
    }

    pub fn local_i32s(&mut self, count: u32) -> &mut Self {
        self.extra_i32_locals = count;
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

    pub fn br_table(&mut self, targets: &[u32], default: u32) -> &mut Self {
        self.mark_non_narrow(0x0e);
        self.body.push(0x0e);
        write_u32_leb(&mut self.body, targets.len() as u32);
        for &t in targets {
            write_u32_leb(&mut self.body, t);
        }
        write_u32_leb(&mut self.body, default);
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

    pub fn i32_lt_u(&mut self) -> &mut Self {
        self.body.push(0x49);
        self
    }

    pub fn i32_gt_u(&mut self) -> &mut Self {
        self.mark_non_narrow(0x4b);
        self.body.push(0x4b);
        self
    }

    pub fn i32_le_s(&mut self) -> &mut Self {
        self.body.push(0x4c);
        self
    }

    pub fn i32_le_u(&mut self) -> &mut Self {
        self.mark_non_narrow(0x4d);
        self.body.push(0x4d);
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

    pub fn i32_shr_u(&mut self) -> &mut Self {
        self.body.push(0x76);
        self
    }

    pub fn i32_rotl(&mut self) -> &mut Self {
        self.mark_non_narrow(0x77);
        self.body.push(0x77);
        self
    }

    pub fn i32_rotr(&mut self) -> &mut Self {
        self.mark_non_narrow(0x78);
        self.body.push(0x78);
        self
    }

    pub fn finish(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.body.len() + 48);
        out.extend_from_slice(&WASM_HEADER);

        write_section(&mut out, SEC_TYPE, &[0x01, 0x60, 0x01, 0x7f, 0x01, 0x7f]);
        write_section(&mut out, SEC_FUNCTION, &[0x01, 0x00]);

        let mut exp = Vec::with_capacity(self.export_name.len() + 6);
        write_u32_leb(&mut exp, 1);
        write_u32_leb(&mut exp, self.export_name.len() as u32);
        exp.extend_from_slice(self.export_name.as_bytes());
        exp.push(0x00);
        write_u32_leb(&mut exp, 0);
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

        out
    }

    pub fn finish_verified(&self) -> Result<Vec<u8>, ParseError> {
        let bytes = self.finish();
        parse_det_wasm(&bytes)?;
        Ok(bytes)
    }

    pub fn finish_narrow_verified(&self) -> Result<Vec<u8>, ParseError> {
        if let Some(op) = self.first_non_narrow_op {
            return Err(ParseError::UnsupportedOpcode(op));
        }
        self.finish_verified()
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
