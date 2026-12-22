//! Stage 5 `PR-55` self-hosted compiler part 1: `part lex_parse` (`0x3024_xxxx`).
//!
//! Zero external crates, zero `unsafe` in library code, zero `holw_core::{hol,core,cas}` imports
//! (strictly `holw_core::seed::SeedCore` and `holw_sdk::*`).

#![forbid(unsafe_code)]

extern crate alloc;

pub mod core_no_std;
#[path = "../proofs/mod.rs"]
pub mod proofs;
pub mod wasm_part;

pub use core_no_std::audit::run_defaults_audit;
pub use core_no_std::cnl::{parse_cnl, render_cnl, CnlMode};
pub use core_no_std::elaborate::{
    elaborate_wrela, format_hol_use_pin_form, parse_hol_use_pin_form, C_MIR_USE_PIN,
};
pub use core_no_std::hash_v2::{
    bytes_to_hex, hex_to_bytes, hex_to_digest128, hv2_tagged, TAG_V2_DEFAULTS, TAG_V2_HOLFILE,
    TAG_V2_MIR, TAG_V2_MODULE,
};
pub use core_no_std::hol_emit::{
    check_pinned_hol_str, elaborate_domain_logic_hol, PinnedHolCheckOut,
};
pub use core_no_std::lexer_parser::{parse_wrela, ProgramAst};
pub use core_no_std::mir2::{
    decode_mir2, encode_mir2, is_valid_ident, is_valid_reason, law_bucket, law_from_name,
    law_is_relaxable, law_name, mir_digest, override_allowed, validate_mir_wf, BufferElem,
    BufferEntry, BuiltinId, ChoiceDom, ChoiceEntry, CmpOp, ContractEntry, DeployEntry,
    EffectEntry, EmitEntry, ErrorSpan, EventAuth, EventEntry, EvictPolicy, GuardEntry, InvEntry,
    LimitEntry, MirBinaryOp, MirExpr, MirExprKind, MirMachine, MirRelaxation, MirScenario,
    MirType, MirUnaryOp, ObjectiveEntry, OptDirection, OverrideEntry, OverrideSpec, Param,
    PartCallEntry, PartEntry, ProjectDefaults, RelaxationKind, ScenarioKind, ScenarioStep,
    SourceMap, StateEntry, Strength, TransitionEntry, TransitionKind, TypeEntry, UsePin,
    ViewEntry, MAX_EXPR_DEPTH, MAX_MIR2_BYTES, SAFE_DEFAULTS_V1_ALL,
};
pub use core_no_std::protocol::{
    decode_lp5o, dispatch_lp5r, encode_lp5o, encode_lp5r, DecodedLp5o, DEFAULT_LP_FUEL_BUDGET,
    LP5O_MAGIC, LP5R_MAGIC, OP_CHECK_PINNED_HOL, OP_DEFAULTS_AUDIT, OP_PARSE_CNL,
    OP_PARSE_ELABORATE, OP_RENDER_CNL, STATUS_ERR, STATUS_OK, STATUS_OUT_OF_FUEL,
};
pub use wasm_part::{lex_parse_module_digest, LexParseDetWasmRunner, LEX_PARSE_DETWASM};
