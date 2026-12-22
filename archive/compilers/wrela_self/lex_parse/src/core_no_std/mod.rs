//! Pure `no_std` + `alloc` implementation of Stage 5 `part lex_parse`.
//!
//! Shared verbatim between the native Rust library crate and the standalone
//! zero-import DetWasm (`LP5R`/`LP5O`) module (`part_abi_version() -> 5`).
//!
//! Zero external crates, zero `unsafe`, zero `HashMap`/`HashSet`, zero wall-clock
//! or ambient I/O.

pub mod audit;
pub mod cnl;
pub mod elaborate;
pub mod hash_v2;
pub mod hol_emit;
pub mod lexer_parser;
pub mod mir2;
pub mod protocol;
