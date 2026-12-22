//! Deterministic Lock 2 §7.3 JSON writer and minimal parser.
//! Zero `serde`, zero floats, BTree-ordered, total error returns.

use std::collections::BTreeMap;

/// Maximum exact integer in IEEE-754 double-precision JSON consumers (`2^53`).
pub const MAX_JSON_SAFE_INT: u64 = 1u64 << 53;

/// Escape a string according to Lock 2 §7.3 minimal JSON escaping rules.
pub fn escape_json_str(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if (c as u32) < 0x20 => {
                let code = c as u32;
                let hi = hex_nibble(((code >> 4) & 0x0f) as u8);
                let lo = hex_nibble((code & 0x0f) as u8);
                out.push_str("\\u00");
                out.push(hi);
                out.push(lo);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Format a u64 as lowercase `0x...` hex JSON string (padded to 16 digits if requested).
pub fn fmt_u64_hex16(v: u64) -> String {
    format!("0x{v:016x}")
}

/// Format a u64 as minimal lowercase `0x...` hex string.
pub fn fmt_u64_hex(v: u64) -> String {
    format!("0x{v:x}")
}

/// Push a u64 as a JSON integer if `<= 2^53`, otherwise as a `"0x..."` string (Lock 2 §3.1 & §7.3).
pub fn push_u64_json(v: u64, out: &mut String) {
    if v <= MAX_JSON_SAFE_INT {
        out.push_str(&v.to_string());
    } else {
        out.push('"');
        out.push_str(&fmt_u64_hex(v));
        out.push('"');
    }
}

/// Truncate a string to at most `max_chars` characters, appending `…` if truncated (Lock 2 §5.4).
pub fn truncate_ellipsis(s: &str, max_chars: usize) -> String {
    let count = s.chars().count();
    if count <= max_chars {
        return s.to_owned();
    }
    if max_chars == 0 {
        return String::new();
    }
    let mut out = String::with_capacity(max_chars + 3);
    for ch in s.chars().take(max_chars.saturating_sub(1)) {
        out.push(ch);
    }
    out.push('…');
    out
}

/// Lowercase hex encoding for arbitrary bytes.
pub fn hex_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(hex_nibble(b >> 4));
        out.push(hex_nibble(b & 0x0f));
    }
    out
}

/// Decode a lowercase or uppercase hex string (optional `0x` prefix).
pub fn hex_decode(s: &str) -> Result<Vec<u8>, String> {
    let raw = s.strip_prefix("0x").unwrap_or(s);
    if !raw.len().is_multiple_of(2) {
        return Err("odd-length hex string".to_owned());
    }
    let bytes = raw.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let mut i = 0usize;
    while i < bytes.len() {
        let hi = decode_nibble(bytes[i]).ok_or_else(|| "invalid hex nibble".to_owned())?;
        let lo = decode_nibble(bytes[i + 1]).ok_or_else(|| "invalid hex nibble".to_owned())?;
        out.push((hi << 4) | lo);
        i += 2;
    }
    Ok(out)
}

#[inline]
fn hex_nibble(n: u8) -> char {
    match n & 0x0f {
        0..=9 => (b'0' + (n & 0x0f)) as char,
        v => (b'a' + (v - 10)) as char,
    }
}

#[inline]
fn decode_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

// ============================================================================
// Minimal Deterministic JSON Parser (BTreeMap-backed, integer-only, zero floats)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JsonVal {
    Null,
    Bool(bool),
    Int(i64),
    Uint(u64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    pub fn as_obj(&self) -> Option<&BTreeMap<String, JsonVal>> {
        match self {
            Self::Obj(m) => Some(m),
            _ => None,
        }
    }

    pub fn as_arr(&self) -> Option<&[JsonVal]> {
        match self {
            Self::Arr(v) => Some(v),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Self::Uint(u) => Some(*u),
            Self::Int(i) if *i >= 0 => Some(*i as u64),
            Self::Str(s) => {
                if let Some(hex) = s.strip_prefix("0x") {
                    u64::from_str_radix(hex, 16).ok()
                } else {
                    s.parse::<u64>().ok()
                }
            }
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn get(&self, key: &str) -> Option<&JsonVal> {
        self.as_obj()?.get(key)
    }

    pub fn to_compact_json(&self) -> String {
        let mut out = String::new();
        self.write_to(&mut out);
        out
    }

    pub fn write_to(&self, out: &mut String) {
        match self {
            Self::Null => out.push_str("null"),
            Self::Bool(true) => out.push_str("true"),
            Self::Bool(false) => out.push_str("false"),
            Self::Int(i) => out.push_str(&i.to_string()),
            Self::Uint(u) => push_u64_json(*u, out),
            Self::Str(s) => escape_json_str(s, out),
            Self::Arr(items) => {
                out.push('[');
                for (idx, item) in items.iter().enumerate() {
                    if idx > 0 {
                        out.push(',');
                    }
                    item.write_to(out);
                }
                out.push(']');
            }
            Self::Obj(map) => {
                out.push('{');
                for (idx, (k, v)) in map.iter().enumerate() {
                    if idx > 0 {
                        out.push(',');
                    }
                    escape_json_str(k, out);
                    out.push(':');
                    v.write_to(out);
                }
                out.push('}');
            }
        }
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
}

const MAX_JSON_DEPTH: usize = 128;

pub fn parse_json(input: &str) -> Result<JsonVal, String> {
    let mut p = JsonParser {
        bytes: input.as_bytes(),
        pos: 0,
        depth: 0,
    };
    p.skip_ws();
    let val = p.parse_val()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(format!("trailing json bytes at offset {}", p.pos));
    }
    Ok(val)
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\r' | b'\n')
        {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_val(&mut self) -> Result<JsonVal, String> {
        if self.depth >= MAX_JSON_DEPTH {
            return Err("json nesting depth exceeded".to_owned());
        }
        self.skip_ws();
        let b = self.peek().ok_or_else(|| "unexpected eof in json".to_owned())?;
        match b {
            b'n' => self.parse_lit(b"null", JsonVal::Null),
            b't' => self.parse_lit(b"true", JsonVal::Bool(true)),
            b'f' => self.parse_lit(b"false", JsonVal::Bool(false)),
            b'"' => Ok(JsonVal::Str(self.parse_str()?)),
            b'[' => self.parse_arr(),
            b'{' => self.parse_obj(),
            b'-' | b'0'..=b'9' => self.parse_num(),
            other => Err(format!("unexpected json byte 0x{other:02x} at {}", self.pos)),
        }
    }

    fn parse_lit(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        let end = self.pos.saturating_add(lit.len());
        if self.bytes.get(self.pos..end) == Some(lit) {
            self.pos = end;
            Ok(val)
        } else {
            Err(format!("invalid json literal at {}", self.pos))
        }
    }

    fn parse_str(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err("expected '\"'".to_owned());
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = self
                    .peek()
                    .ok_or_else(|| "unterminated json escape".to_owned())?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\x08'),
                    b'f' => out.push('\x0c'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let end = self.pos.saturating_add(4);
                        let hex_slice = self
                            .bytes
                            .get(self.pos..end)
                            .ok_or_else(|| "truncated \\u escape".to_owned())?;
                        let hex_str = std::str::from_utf8(hex_slice)
                            .map_err(|_| "invalid utf8 in \\u escape".to_owned())?;
                        let code = u32::from_str_radix(hex_str, 16)
                            .map_err(|_| "invalid hex in \\u escape".to_owned())?;
                        let ch = char::from_u32(code)
                            .ok_or_else(|| "invalid unicode scalar in \\u escape".to_owned())?;
                        out.push(ch);
                        self.pos = end;
                    }
                    _ => return Err("unknown json escape".to_owned()),
                }
            } else {
                // Read UTF-8 scalar cleanly
                let rest = std::str::from_utf8(&self.bytes[self.pos..])
                    .map_err(|_| "invalid utf8 in json string".to_owned())?;
                let ch = rest
                    .chars()
                    .next()
                    .ok_or_else(|| "unexpected eof in json string".to_owned())?;
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err("unterminated json string".to_owned())
    }

    fn parse_num(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        let digit_start = self.pos;
        while let Some(b) = self.peek() {
            if b.is_ascii_digit() {
                self.pos += 1;
            } else {
                break;
            }
        }
        if self.pos == digit_start {
            return Err("empty json number".to_owned());
        }
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            return Err("floats are forbidden in deterministic Wrela JSON".to_owned());
        }
        let slice = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| "invalid utf8 in number".to_owned())?;
        if slice.starts_with('-') {
            let v = slice
                .parse::<i64>()
                .map_err(|_| "i64 overflow in json".to_owned())?;
            Ok(JsonVal::Int(v))
        } else {
            let v = slice
                .parse::<u64>()
                .map_err(|_| "u64 overflow in json".to_owned())?;
            Ok(JsonVal::Uint(v))
        }
    }

    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '['
        self.depth += 1;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_val()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(JsonVal::Arr(items));
                }
                _ => return Err("expected ',' or ']' in json array".to_owned()),
            }
        }
    }

    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '{'
        self.depth += 1;
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(JsonVal::Obj(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_str()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err("expected ':' in json object".to_owned());
            }
            self.pos += 1;
            let val = self.parse_val()?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    self.depth -= 1;
                    return Ok(JsonVal::Obj(map));
                }
                _ => return Err("expected ',' or '}' in json object".to_owned()),
            }
        }
    }
}
