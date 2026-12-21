#![forbid(unsafe_code)]

//! Pure `0x07` coalgebraic `InteractionTree` effects, relational `Handler`,
//! `ClosedEffects`, `FailClosedExternal`, and shared balanced `.hol` table
//! schemas (`archive/theories/src/effects_v2.rs`).
//!
//! Owns disjoint ID blocks:
//! - `0x3030_0000..=0x3030_FFFF`: `ITree`, `StepRes`, `FailEvent`, `EffectSig`,
//!   relational `Handler`, `TraceEvent`, all 28 `EffectReq` tags (`TY_EFF_REQ =
//!   0x3030_0001`), `EffectReply` (`TY_EFF_REPLY = 0x3030_0002`), 5-clause
//!   `ITreeExec`, `ITreeRefines`, `ITreeQuotRefines`, `HandlerSimulates`,
//!   `ClosedEffects`, `FailClosedExternal`, and ITree combinators.
//! - `0x3034_0000..=0x3034_007F`: shared balanced `.hol` schema constructors
//!   (`C_TBL_LEAF = 0x3034_0010`, `C_TBL_NODE = 0x3034_0011`, `C_TBL_EMPTY =
//!   0x3034_0012`, `BytesTree = 0x3034_0013..0014`, `SyscallRow = 0x3034_0021`,
//!   `AbiRow = 0x3034_0022`, `WebApiRow = 0x3034_0023`, `WgslOpRow =
//!   0x3034_0024`, `GpuDispatchOpRow = 0x3034_0025`, `DetParHook =
//!   0x3034_0030`).
//!
//! Every type is constructed conservatively via witnessed `DefType`, every
//! combinator and predicate via conservative `DefConst`, and every theorem
//! replays cleanly in `Core` and C99 `SeedCore` (`holw-seed`) under
//! `used_axioms <= 0x07`, empty hypotheses, and zero panicking constructs.

use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TypeId};
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp};

use crate::bv::{
    admit_bv_theory, mk_bv64_of_nat, mk_bv8_of_nat, register_bv_sigs, ty_bv32, ty_bv64, ty_bv8,
    BvTheoryHashes,
};
use crate::godel_switch::{mk_nat_rec, mk_none, mk_some, ty_option};
use crate::logic::{
    mk_app2, mk_app3, mk_app_many, mk_c_exists, mk_c_forall, mk_c_not, mk_c_or, mk_fst, mk_lam,
    mk_lam_many, mk_pair, mk_snd, mk_unit_val, ty_pair, ty_unit, LogicHashes, Step, TheoryArena,
};
use crate::nat_list::{mk_append, mk_cons, mk_nat_suc, mk_nat_zero, mk_nil, ty_list, ty_nat};
use crate::proof_combinators::{
    admit_def_const_safe, admit_factored_thm, admit_record_def_type, admit_unfold_safe, mk_inl,
    mk_inr, mk_sum_case, ty_fun_many, ty_sum, CombError, CombProof, ProofCombinatorHashes,
    RecordDefTypeHashes,
};

// ============================================================================
// Dedicated Constant & Type ID Blocks (`0x3030_xxxx` + `0x3034_0000..=0x3034_007F`)
// ============================================================================

pub const _EFFECTS_V2_ID_RANGE: (u32, u32) = (0x3030_0000, 0x3030_FFFF);
pub const _SCHEMA_TABLE_ID_RANGE: (u32, u32) = (0x3034_0000, 0x3034_007F);

// Exact Lock 3 §1.1 / §2.1 EffectReq & EffectReply & FailEvent types
pub const TY_EFF_REQ: u32 = 0x3030_0001;
pub const TY_EFF_REPLY: u32 = 0x3030_0002;
pub const TY_FAIL_EVENT: u32 = 0x3030_0003;

// EffectReq record helpers: (tag: Bv8, arg0: Bv64, arg1: Bv64, arg2: Bv32, payload: Bytes)
pub const C_ABS_EFF_REQ: u32 = 0x3030_0010;
pub const C_REP_EFF_REQ: u32 = 0x3030_0011;
pub const C_MK_EFF_REQ: u32 = 0x3030_0012;
pub const C_EFF_REQ_TAG: u32 = 0x3030_0013;
pub const C_EFF_REQ_ARG0: u32 = 0x3030_0014;
pub const C_EFF_REQ_ARG1: u32 = 0x3030_0015;
pub const C_EFF_REQ_ARG2: u32 = 0x3030_0016;
pub const C_EFF_REQ_PAYLOAD: u32 = 0x3030_0017;

// EffectReply record helpers: (tag: Bv8, val0: Bv64, val1: Bv32, data: Bytes)
pub const C_ABS_EFF_REPLY: u32 = 0x3030_0020;
pub const C_REP_EFF_REPLY: u32 = 0x3030_0021;
pub const C_MK_EFF_REPLY: u32 = 0x3030_0022;
pub const C_EFF_REPLY_TAG: u32 = 0x3030_0023;
pub const C_EFF_REPLY_VAL0: u32 = 0x3030_0024;
pub const C_EFF_REPLY_VAL1: u32 = 0x3030_0025;
pub const C_EFF_REPLY_DATA: u32 = 0x3030_0026;

// FailEvent record helpers: (step_idx: Bv64, req_tag: Bv8, err_code: Bv32, raw_reply: Bytes)
pub const C_ABS_FAIL_EVENT: u32 = 0x3030_0030;
pub const C_REP_FAIL_EVENT: u32 = 0x3030_0031;
pub const C_MK_FAIL_EVENT: u32 = 0x3030_0032;
pub const C_FAIL_STEP_IDX: u32 = 0x3030_0033;
pub const C_FAIL_REQ_TAG: u32 = 0x3030_0034;
pub const C_FAIL_ERR_CODE: u32 = 0x3030_0035;
pub const C_FAIL_RAW_REPLY: u32 = 0x3030_0036;

// All 28 Lock 3 §2.1 EffectReq tag constants (Bv8 values 0x01..0x11, 0x20..0x25, 0x30..0x34)
pub const C_TAG_FS_OPEN: u32 = 0x3030_0101;
pub const C_TAG_FS_READ: u32 = 0x3030_0102;
pub const C_TAG_FS_WRITE: u32 = 0x3030_0103;
pub const C_TAG_FS_CLOSE: u32 = 0x3030_0104;
pub const C_TAG_FS_SEEK: u32 = 0x3030_0105;
pub const C_TAG_FS_STAT: u32 = 0x3030_0106;
pub const C_TAG_FS_FSYNC_FILE: u32 = 0x3030_0107;
pub const C_TAG_FS_FSYNC_DIR: u32 = 0x3030_0108;
pub const C_TAG_FS_RENAME: u32 = 0x3030_0109;
pub const C_TAG_FS_UNLINK: u32 = 0x3030_010A;
pub const C_TAG_FS_MKDIR: u32 = 0x3030_010B;
pub const C_TAG_FS_READ_DIR: u32 = 0x3030_010C;
pub const C_TAG_MEM_MAP: u32 = 0x3030_010D;
pub const C_TAG_MEM_UNMAP: u32 = 0x3030_010E;
pub const C_TAG_PROC_SPAWN_TCB: u32 = 0x3030_010F;
pub const C_TAG_LOG_FAULT: u32 = 0x3030_0110;
pub const C_TAG_EXIT: u32 = 0x3030_0111;
pub const C_TAG_DOM_PATCH: u32 = 0x3030_0120;
pub const C_TAG_CANVAS_PRESENT: u32 = 0x3030_0121;
pub const C_TAG_NET_FETCH: u32 = 0x3030_0122;
pub const C_TAG_NET_WS: u32 = 0x3030_0123;
pub const C_TAG_ORIGIN_PUT_FLUSH: u32 = 0x3030_0124;
pub const C_TAG_ORIGIN_GET: u32 = 0x3030_0125;
pub const C_TAG_ALLOC_GPU_BUF: u32 = 0x3030_0130;
pub const C_TAG_UPLOAD_BUF: u32 = 0x3030_0131;
pub const C_TAG_SUBMIT_COMPUTE_BATCH: u32 = 0x3030_0132;
pub const C_TAG_PRESENT_TEXTURE: u32 = 0x3030_0133;
pub const C_TAG_READBACK_BUF: u32 = 0x3030_0134;

// All 28 EffectReq constructors
pub const C_REQ_FS_OPEN: u32 = 0x3030_0201;
pub const C_REQ_FS_READ: u32 = 0x3030_0202;
pub const C_REQ_FS_WRITE: u32 = 0x3030_0203;
pub const C_REQ_FS_CLOSE: u32 = 0x3030_0204;
pub const C_REQ_FS_SEEK: u32 = 0x3030_0205;
pub const C_REQ_FS_STAT: u32 = 0x3030_0206;
pub const C_REQ_FS_FSYNC_FILE: u32 = 0x3030_0207;
pub const C_REQ_FS_FSYNC_DIR: u32 = 0x3030_0208;
pub const C_REQ_FS_RENAME: u32 = 0x3030_0209;
pub const C_REQ_FS_UNLINK: u32 = 0x3030_020A;
pub const C_REQ_FS_MKDIR: u32 = 0x3030_020B;
pub const C_REQ_FS_READ_DIR: u32 = 0x3030_020C;
pub const C_REQ_MEM_MAP: u32 = 0x3030_020D;
pub const C_REQ_MEM_UNMAP: u32 = 0x3030_020E;
pub const C_REQ_PROC_SPAWN_TCB: u32 = 0x3030_020F;
pub const C_REQ_LOG_FAULT: u32 = 0x3030_0210;
pub const C_REQ_EXIT: u32 = 0x3030_0211;
pub const C_REQ_DOM_PATCH: u32 = 0x3030_0220;
pub const C_REQ_CANVAS_PRESENT: u32 = 0x3030_0221;
pub const C_REQ_NET_FETCH: u32 = 0x3030_0222;
pub const C_REQ_NET_WS: u32 = 0x3030_0223;
pub const C_REQ_ORIGIN_PUT_FLUSH: u32 = 0x3030_0224;
pub const C_REQ_ORIGIN_GET: u32 = 0x3030_0225;
pub const C_REQ_ALLOC_GPU_BUF: u32 = 0x3030_0230;
pub const C_REQ_UPLOAD_BUF: u32 = 0x3030_0231;
pub const C_REQ_SUBMIT_COMPUTE_BATCH: u32 = 0x3030_0232;
pub const C_REQ_PRESENT_TEXTURE: u32 = 0x3030_0233;
pub const C_REQ_READBACK_BUF: u32 = 0x3030_0234;

// ProcSpawnTcb kinds & EffectReply constructors
pub const C_PROC_SPAWN_HOLW_SEED: u32 = 0x3030_0241;
pub const C_PROC_SPAWN_LAUNCHER: u32 = 0x3030_0242;

pub const C_REPLY_OK: u32 = 0x3030_0250;
pub const C_REPLY_ERR: u32 = 0x3030_0251;
pub const C_REPLY_FD: u32 = 0x3030_0252;
pub const C_REPLY_BYTES: u32 = 0x3030_0253;
pub const C_REPLY_COUNT: u32 = 0x3030_0254;
pub const C_REPLY_COUNT64: u32 = 0x3030_0255;
pub const C_REPLY_STAT: u32 = 0x3030_0256;
pub const C_REPLY_ADDR: u32 = 0x3030_0257;
pub const C_REPLY_PROC: u32 = 0x3030_0258;
pub const C_REPLY_OPT_BYTES: u32 = 0x3030_0259;
pub const C_REPLY_GPU_BUF: u32 = 0x3030_025A;

// Lock 3 §1.3 FailClosedExternal domain tag (`WRELA-V2-FAIL-TRACE\0`, 20 bytes)
pub const C_FAIL_TRACE_DOMAIN_TAG: u32 = 0x3030_0280;

// Polymorphic StepRes ('s, 'req, 'ret)
pub const C_STEP_RET: u32 = 0x3030_0300;
pub const C_STEP_REQ: u32 = 0x3030_0301;
pub const C_STEP_TAU: u32 = 0x3030_0302;
pub const C_STEP_FAULT: u32 = 0x3030_0303;
pub const C_STEP_RES_CASE: u32 = 0x3030_0304;
pub const C_STEP_RES_MAP_STATE: u32 = 0x3030_0305;

// Polymorphic TraceEvent ('req, 'rep, 'ret)
pub const C_EV_IO: u32 = 0x3030_0310;
pub const C_EV_CRASH: u32 = 0x3030_0311;
pub const C_EV_RETURN: u32 = 0x3030_0312;
pub const C_EV_FAIL_CLOSED: u32 = 0x3030_0313;

// Polymorphic ITree ('s, 'req, 'rep, 'ret)
pub const C_MK_ITREE: u32 = 0x3030_0320;
pub const C_ITREE_INIT: u32 = 0x3030_0321;
pub const C_ITREE_RECOVER: u32 = 0x3030_0322;
pub const C_ITREE_STEP: u32 = 0x3030_0323;

// Polymorphic EffectSig ('req, 'rep)
pub const C_MK_EFF_SIG: u32 = 0x3030_0330;
pub const C_SIG_TAG_OF: u32 = 0x3030_0331;
pub const C_SIG_VALID_REQ: u32 = 0x3030_0332;
pub const C_SIG_VALID_REPLY: u32 = 0x3030_0333;

// Polymorphic relational Handler ('w, 'req, 'rep)
pub const C_MK_HANDLER: u32 = 0x3030_0340;
pub const C_HANDLER_STEP: u32 = 0x3030_0341;
pub const C_HANDLER_CRASH: u32 = 0x3030_0342;

// 5-clause ITreeExec & refinement / safety / capability / fail-closed predicates
pub const C_ITREE_EXEC: u32 = 0x3030_0401;
pub const C_ITREE_TRACE_OF: u32 = 0x3030_0402;
pub const C_ITREE_TRACE_EQUIV: u32 = 0x3030_0403;
pub const C_ITREE_REFINES: u32 = 0x3030_0404;
pub const C_ITREE_QUOT_REFINES: u32 = 0x3030_0405;
pub const C_ITREE_SAFE: u32 = 0x3030_0406;
pub const C_HANDLER_SIMULATES: u32 = 0x3030_0407;
pub const C_ITREE_FWD_SIM: u32 = 0x3030_0408;
pub const C_CLOSED_EFFECTS: u32 = 0x3030_0409;
pub const C_MINE_ALLOW_PRED: u32 = 0x3030_040A;
pub const C_FAIL_CLOSED_EXTERNAL: u32 = 0x3030_040B;

// ITree combinators
pub const C_ITREE_RET: u32 = 0x3030_0500;
pub const C_ITREE_BIND: u32 = 0x3030_0501;
pub const C_ITREE_HANDLE: u32 = 0x3030_0502;
pub const C_ITREE_RUN_N: u32 = 0x3030_0503;

// ============================================================================
// Shared Balanced `.hol` Table Schema IDs (`0x3034_0000..=0x3034_007F`)
// Exact Lock 3 §1.1 IDs!
// ============================================================================

pub const C_TBL_LEAF: u32 = 0x3034_0010;
pub const C_TBL_NODE: u32 = 0x3034_0011;
pub const C_TBL_EMPTY: u32 = 0x3034_0012;
pub const C_BYTES_TREE_LEAF: u32 = 0x3034_0013;
pub const C_BYTES_TREE_NODE: u32 = 0x3034_0014;

pub const TY_SYSCALL_ROW: u32 = 0x3034_0021;
pub const TY_ABI_ROW: u32 = 0x3034_0022;
pub const TY_WEB_API_ROW: u32 = 0x3034_0023;
pub const TY_WGSL_OP_ROW: u32 = 0x3034_0024;
pub const TY_GPU_DISPATCH_OP_ROW: u32 = 0x3034_0025;
pub const TY_DET_PAR_HOOK: u32 = 0x3034_0030;

// SyscallRow helpers (nr: Bv64, req_tag: Bv8, arg_count: Bv8, flags: Bv32)
pub const C_ABS_SYSCALL_ROW: u32 = 0x3034_0040;
pub const C_REP_SYSCALL_ROW: u32 = 0x3034_0041;
pub const C_MK_SYSCALL_ROW: u32 = 0x3034_0042;
pub const C_SYSCALL_NR: u32 = 0x3034_0043;
pub const C_SYSCALL_REQ_TAG: u32 = 0x3034_0044;
pub const C_SYSCALL_ARG_COUNT: u32 = 0x3034_0045;
pub const C_SYSCALL_FLAGS: u32 = 0x3034_0046;

// AbiRow helpers (sym_id: Bv32, req_tag: Bv8, arg_count: Bv8, flags: Bv32)
pub const C_ABS_ABI_ROW: u32 = 0x3034_0048;
pub const C_REP_ABI_ROW: u32 = 0x3034_0049;
pub const C_MK_ABI_ROW: u32 = 0x3034_004A;
pub const C_ABI_SYM_ID: u32 = 0x3034_004B;
pub const C_ABI_REQ_TAG: u32 = 0x3034_004C;
pub const C_ABI_ARG_COUNT: u32 = 0x3034_004D;
pub const C_ABI_FLAGS: u32 = 0x3034_004E;

// WebApiRow helpers (api_id: Bv32, req_tag: Bv8, allowed: bool, flags: Bv32)
pub const C_ABS_WEB_API_ROW: u32 = 0x3034_0050;
pub const C_REP_WEB_API_ROW: u32 = 0x3034_0051;
pub const C_MK_WEB_API_ROW: u32 = 0x3034_0052;
pub const C_WEB_API_ID: u32 = 0x3034_0053;
pub const C_WEB_API_REQ_TAG: u32 = 0x3034_0054;
pub const C_WEB_API_ALLOWED: u32 = 0x3034_0055;
pub const C_WEB_API_FLAGS: u32 = 0x3034_0056;

// WgslOpRow helpers (op_id: Bv32, arity: Bv8, det_ok: bool, flags: Bv32)
pub const C_ABS_WGSL_OP_ROW: u32 = 0x3034_0058;
pub const C_REP_WGSL_OP_ROW: u32 = 0x3034_0059;
pub const C_MK_WGSL_OP_ROW: u32 = 0x3034_005A;
pub const C_WGSL_OP_ID: u32 = 0x3034_005B;
pub const C_WGSL_OP_ARITY: u32 = 0x3034_005C;
pub const C_WGSL_OP_DET_OK: u32 = 0x3034_005D;
pub const C_WGSL_OP_FLAGS: u32 = 0x3034_005E;

// GpuDispatchOpRow helpers (op_id: Bv32, req_tag: Bv8, barrier_mask: Bv32, flags: Bv32)
pub const C_ABS_GPU_DISPATCH_OP_ROW: u32 = 0x3034_0060;
pub const C_REP_GPU_DISPATCH_OP_ROW: u32 = 0x3034_0061;
pub const C_MK_GPU_DISPATCH_OP_ROW: u32 = 0x3034_0062;
pub const C_GPU_DISPATCH_OP_ID: u32 = 0x3034_0063;
pub const C_GPU_DISPATCH_REQ_TAG: u32 = 0x3034_0064;
pub const C_GPU_DISPATCH_BARRIER_MASK: u32 = 0x3034_0065;
pub const C_GPU_DISPATCH_FLAGS: u32 = 0x3034_0066;

// DetParHook helpers (hook_id: Bv32, wg_size: Bv32, max_elems: Bv64, deterministic: bool)
pub const C_ABS_DET_PAR_HOOK: u32 = 0x3034_0068;
pub const C_REP_DET_PAR_HOOK: u32 = 0x3034_0069;
pub const C_MK_DET_PAR_HOOK: u32 = 0x3034_006A;
pub const C_DET_PAR_HOOK_ID: u32 = 0x3034_006B;
pub const C_DET_PAR_WG_SIZE: u32 = 0x3034_006C;
pub const C_DET_PAR_MAX_ELEMS: u32 = 0x3034_006D;
pub const C_DET_PAR_DETERMINISTIC: u32 = 0x3034_006E;

/// Exact 28 `(tag_const_id, req_ctor_id, tag_u8)` triples from Lock 3 §2.1.
pub const ALL_EFFECT_REQ_TAGS: &[(u32, u32, u8)] = &[
    (C_TAG_FS_OPEN, C_REQ_FS_OPEN, 0x01),
    (C_TAG_FS_READ, C_REQ_FS_READ, 0x02),
    (C_TAG_FS_WRITE, C_REQ_FS_WRITE, 0x03),
    (C_TAG_FS_CLOSE, C_REQ_FS_CLOSE, 0x04),
    (C_TAG_FS_SEEK, C_REQ_FS_SEEK, 0x05),
    (C_TAG_FS_STAT, C_REQ_FS_STAT, 0x06),
    (C_TAG_FS_FSYNC_FILE, C_REQ_FS_FSYNC_FILE, 0x07),
    (C_TAG_FS_FSYNC_DIR, C_REQ_FS_FSYNC_DIR, 0x08),
    (C_TAG_FS_RENAME, C_REQ_FS_RENAME, 0x09),
    (C_TAG_FS_UNLINK, C_REQ_FS_UNLINK, 0x0A),
    (C_TAG_FS_MKDIR, C_REQ_FS_MKDIR, 0x0B),
    (C_TAG_FS_READ_DIR, C_REQ_FS_READ_DIR, 0x0C),
    (C_TAG_MEM_MAP, C_REQ_MEM_MAP, 0x0D),
    (C_TAG_MEM_UNMAP, C_REQ_MEM_UNMAP, 0x0E),
    (C_TAG_PROC_SPAWN_TCB, C_REQ_PROC_SPAWN_TCB, 0x0F),
    (C_TAG_LOG_FAULT, C_REQ_LOG_FAULT, 0x10),
    (C_TAG_EXIT, C_REQ_EXIT, 0x11),
    (C_TAG_DOM_PATCH, C_REQ_DOM_PATCH, 0x20),
    (C_TAG_CANVAS_PRESENT, C_REQ_CANVAS_PRESENT, 0x21),
    (C_TAG_NET_FETCH, C_REQ_NET_FETCH, 0x22),
    (C_TAG_NET_WS, C_REQ_NET_WS, 0x23),
    (C_TAG_ORIGIN_PUT_FLUSH, C_REQ_ORIGIN_PUT_FLUSH, 0x24),
    (C_TAG_ORIGIN_GET, C_REQ_ORIGIN_GET, 0x25),
    (C_TAG_ALLOC_GPU_BUF, C_REQ_ALLOC_GPU_BUF, 0x30),
    (C_TAG_UPLOAD_BUF, C_REQ_UPLOAD_BUF, 0x31),
    (C_TAG_SUBMIT_COMPUTE_BATCH, C_REQ_SUBMIT_COMPUTE_BATCH, 0x32),
    (C_TAG_PRESENT_TEXTURE, C_REQ_PRESENT_TEXTURE, 0x33),
    (C_TAG_READBACK_BUF, C_REQ_READBACK_BUF, 0x34),
];

/// All `0x3030_xxxx` constant & type IDs defined by `effects_v2.rs`.
pub const ALL_EFFECTS_V2_3030_IDS: &[u32] = &[
    TY_EFF_REQ,
    TY_EFF_REPLY,
    TY_FAIL_EVENT,
    C_ABS_EFF_REQ,
    C_REP_EFF_REQ,
    C_MK_EFF_REQ,
    C_EFF_REQ_TAG,
    C_EFF_REQ_ARG0,
    C_EFF_REQ_ARG1,
    C_EFF_REQ_ARG2,
    C_EFF_REQ_PAYLOAD,
    C_ABS_EFF_REPLY,
    C_REP_EFF_REPLY,
    C_MK_EFF_REPLY,
    C_EFF_REPLY_TAG,
    C_EFF_REPLY_VAL0,
    C_EFF_REPLY_VAL1,
    C_EFF_REPLY_DATA,
    C_ABS_FAIL_EVENT,
    C_REP_FAIL_EVENT,
    C_MK_FAIL_EVENT,
    C_FAIL_STEP_IDX,
    C_FAIL_REQ_TAG,
    C_FAIL_ERR_CODE,
    C_FAIL_RAW_REPLY,
    C_TAG_FS_OPEN,
    C_TAG_FS_READ,
    C_TAG_FS_WRITE,
    C_TAG_FS_CLOSE,
    C_TAG_FS_SEEK,
    C_TAG_FS_STAT,
    C_TAG_FS_FSYNC_FILE,
    C_TAG_FS_FSYNC_DIR,
    C_TAG_FS_RENAME,
    C_TAG_FS_UNLINK,
    C_TAG_FS_MKDIR,
    C_TAG_FS_READ_DIR,
    C_TAG_MEM_MAP,
    C_TAG_MEM_UNMAP,
    C_TAG_PROC_SPAWN_TCB,
    C_TAG_LOG_FAULT,
    C_TAG_EXIT,
    C_TAG_DOM_PATCH,
    C_TAG_CANVAS_PRESENT,
    C_TAG_NET_FETCH,
    C_TAG_NET_WS,
    C_TAG_ORIGIN_PUT_FLUSH,
    C_TAG_ORIGIN_GET,
    C_TAG_ALLOC_GPU_BUF,
    C_TAG_UPLOAD_BUF,
    C_TAG_SUBMIT_COMPUTE_BATCH,
    C_TAG_PRESENT_TEXTURE,
    C_TAG_READBACK_BUF,
    C_REQ_FS_OPEN,
    C_REQ_FS_READ,
    C_REQ_FS_WRITE,
    C_REQ_FS_CLOSE,
    C_REQ_FS_SEEK,
    C_REQ_FS_STAT,
    C_REQ_FS_FSYNC_FILE,
    C_REQ_FS_FSYNC_DIR,
    C_REQ_FS_RENAME,
    C_REQ_FS_UNLINK,
    C_REQ_FS_MKDIR,
    C_REQ_FS_READ_DIR,
    C_REQ_MEM_MAP,
    C_REQ_MEM_UNMAP,
    C_REQ_PROC_SPAWN_TCB,
    C_REQ_LOG_FAULT,
    C_REQ_EXIT,
    C_REQ_DOM_PATCH,
    C_REQ_CANVAS_PRESENT,
    C_REQ_NET_FETCH,
    C_REQ_NET_WS,
    C_REQ_ORIGIN_PUT_FLUSH,
    C_REQ_ORIGIN_GET,
    C_REQ_ALLOC_GPU_BUF,
    C_REQ_UPLOAD_BUF,
    C_REQ_SUBMIT_COMPUTE_BATCH,
    C_REQ_PRESENT_TEXTURE,
    C_REQ_READBACK_BUF,
    C_PROC_SPAWN_HOLW_SEED,
    C_PROC_SPAWN_LAUNCHER,
    C_REPLY_OK,
    C_REPLY_ERR,
    C_REPLY_FD,
    C_REPLY_BYTES,
    C_REPLY_COUNT,
    C_REPLY_COUNT64,
    C_REPLY_STAT,
    C_REPLY_ADDR,
    C_REPLY_PROC,
    C_REPLY_OPT_BYTES,
    C_REPLY_GPU_BUF,
    C_FAIL_TRACE_DOMAIN_TAG,
    C_STEP_RET,
    C_STEP_REQ,
    C_STEP_TAU,
    C_STEP_FAULT,
    C_STEP_RES_CASE,
    C_STEP_RES_MAP_STATE,
    C_EV_IO,
    C_EV_CRASH,
    C_EV_RETURN,
    C_EV_FAIL_CLOSED,
    C_MK_ITREE,
    C_ITREE_INIT,
    C_ITREE_RECOVER,
    C_ITREE_STEP,
    C_MK_EFF_SIG,
    C_SIG_TAG_OF,
    C_SIG_VALID_REQ,
    C_SIG_VALID_REPLY,
    C_MK_HANDLER,
    C_HANDLER_STEP,
    C_HANDLER_CRASH,
    C_ITREE_EXEC,
    C_ITREE_TRACE_OF,
    C_ITREE_TRACE_EQUIV,
    C_ITREE_REFINES,
    C_ITREE_QUOT_REFINES,
    C_ITREE_SAFE,
    C_HANDLER_SIMULATES,
    C_ITREE_FWD_SIM,
    C_CLOSED_EFFECTS,
    C_MINE_ALLOW_PRED,
    C_FAIL_CLOSED_EXTERNAL,
    C_ITREE_RET,
    C_ITREE_BIND,
    C_ITREE_HANDLE,
    C_ITREE_RUN_N,
];

/// All `0x3034_0000..=0x3034_007F` schema constant & type IDs defined by `effects_v2.rs`.
pub const ALL_EFFECTS_V2_3034_IDS: &[u32] = &[
    C_TBL_LEAF,
    C_TBL_NODE,
    C_TBL_EMPTY,
    C_BYTES_TREE_LEAF,
    C_BYTES_TREE_NODE,
    TY_SYSCALL_ROW,
    TY_ABI_ROW,
    TY_WEB_API_ROW,
    TY_WGSL_OP_ROW,
    TY_GPU_DISPATCH_OP_ROW,
    TY_DET_PAR_HOOK,
    C_ABS_SYSCALL_ROW,
    C_REP_SYSCALL_ROW,
    C_MK_SYSCALL_ROW,
    C_SYSCALL_NR,
    C_SYSCALL_REQ_TAG,
    C_SYSCALL_ARG_COUNT,
    C_SYSCALL_FLAGS,
    C_ABS_ABI_ROW,
    C_REP_ABI_ROW,
    C_MK_ABI_ROW,
    C_ABI_SYM_ID,
    C_ABI_REQ_TAG,
    C_ABI_ARG_COUNT,
    C_ABI_FLAGS,
    C_ABS_WEB_API_ROW,
    C_REP_WEB_API_ROW,
    C_MK_WEB_API_ROW,
    C_WEB_API_ID,
    C_WEB_API_REQ_TAG,
    C_WEB_API_ALLOWED,
    C_WEB_API_FLAGS,
    C_ABS_WGSL_OP_ROW,
    C_REP_WGSL_OP_ROW,
    C_MK_WGSL_OP_ROW,
    C_WGSL_OP_ID,
    C_WGSL_OP_ARITY,
    C_WGSL_OP_DET_OK,
    C_WGSL_OP_FLAGS,
    C_ABS_GPU_DISPATCH_OP_ROW,
    C_REP_GPU_DISPATCH_OP_ROW,
    C_MK_GPU_DISPATCH_OP_ROW,
    C_GPU_DISPATCH_OP_ID,
    C_GPU_DISPATCH_REQ_TAG,
    C_GPU_DISPATCH_BARRIER_MASK,
    C_GPU_DISPATCH_FLAGS,
    C_ABS_DET_PAR_HOOK,
    C_REP_DET_PAR_HOOK,
    C_MK_DET_PAR_HOOK,
    C_DET_PAR_HOOK_ID,
    C_DET_PAR_WG_SIZE,
    C_DET_PAR_MAX_ELEMS,
    C_DET_PAR_DETERMINISTIC,
];

/// Lock 3 §1.3 `FailClosedExternal` domain tag bytes (`WRELA-V2-FAIL-TRACE\0`, 20 bytes).
pub const FAIL_TRACE_DOMAIN_BYTES: &[u8; 20] = b"WRELA-V2-FAIL-TRACE\0";

// ============================================================================
// Type & Term Helpers
// ============================================================================

pub fn ty_bytes(a: &mut HolArena) -> TypeId {
    let b8 = ty_bv8(a);
    ty_list(a, b8)
}

pub fn ty_eff_req(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_EFF_REQ, Vec::new())
}

pub fn ty_eff_reply(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_EFF_REPLY, Vec::new())
}

pub fn ty_fail_event(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_FAIL_EVENT, Vec::new())
}

pub fn ty_step_res(a: &mut HolArena, s_ty: TypeId, req_ty: TypeId, ret_ty: TypeId) -> TypeId {
    let fe = ty_fail_event(a);
    let tau_or_fault = ty_sum(a, s_ty, fe);
    let req_pair = ty_pair(a, s_ty, req_ty);
    let req_or_rest = ty_sum(a, req_pair, tau_or_fault);
    ty_sum(a, ret_ty, req_or_rest)
}

pub fn ty_trace_event(a: &mut HolArena, req_ty: TypeId, rep_ty: TypeId, ret_ty: TypeId) -> TypeId {
    let fe = ty_fail_event(a);
    let bytes = ty_bytes(a);
    let fail_pair = ty_pair(a, fe, bytes);
    let ret_or_fail = ty_sum(a, ret_ty, fail_pair);
    let u = ty_unit(a);
    let crash_or_rest = ty_sum(a, u, ret_or_fail);
    let io_pair = ty_pair(a, req_ty, rep_ty);
    ty_sum(a, io_pair, crash_or_rest)
}

pub fn ty_trace(a: &mut HolArena, req_ty: TypeId, rep_ty: TypeId, ret_ty: TypeId) -> TypeId {
    let ev = ty_trace_event(a, req_ty, rep_ty, ret_ty);
    ty_list(a, ev)
}

pub fn ty_itree(
    a: &mut HolArena,
    s_ty: TypeId,
    req_ty: TypeId,
    rep_ty: TypeId,
    ret_ty: TypeId,
) -> TypeId {
    let opt_rep = ty_option(a, rep_ty);
    let sres = ty_step_res(a, s_ty, req_ty, ret_ty);
    let rec_fn = a.ty_fun(s_ty, s_ty);
    let step_fn = ty_fun_many(a, &[s_ty, opt_rep], sres);
    let inner = ty_pair(a, rec_fn, step_fn);
    ty_pair(a, s_ty, inner)
}

pub fn ty_eff_sig(a: &mut HolArena, req_ty: TypeId, rep_ty: TypeId) -> TypeId {
    let b8 = ty_bv8(a);
    let b = a.ty_bool();
    let tag_fn = a.ty_fun(req_ty, b8);
    let vreq_fn = a.ty_fun(req_ty, b);
    let vrep_fn = ty_fun_many(a, &[req_ty, rep_ty], b);
    let inner = ty_pair(a, vreq_fn, vrep_fn);
    ty_pair(a, tag_fn, inner)
}

pub fn ty_handler(a: &mut HolArena, w_ty: TypeId, req_ty: TypeId, rep_ty: TypeId) -> TypeId {
    let b = a.ty_bool();
    let hstep_ty = ty_fun_many(a, &[w_ty, req_ty, rep_ty, w_ty], b);
    let hcrash_ty = ty_fun_many(a, &[w_ty, w_ty], b);
    ty_pair(a, hstep_ty, hcrash_ty)
}

pub fn ty_syscall_row(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_SYSCALL_ROW, Vec::new())
}

pub fn ty_abi_row(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_ABI_ROW, Vec::new())
}

pub fn ty_web_api_row(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_WEB_API_ROW, Vec::new())
}

pub fn ty_wgsl_op_row(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_WGSL_OP_ROW, Vec::new())
}

pub fn ty_gpu_dispatch_op_row(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_GPU_DISPATCH_OP_ROW, Vec::new())
}

pub fn ty_det_par_hook(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_DET_PAR_HOOK, Vec::new())
}

fn mk_nat_const(a: &mut HolArena, n: u32) -> TermId {
    let mut t = mk_nat_zero(a);
    for _ in 0..n {
        t = mk_nat_suc(a, t);
    }
    t
}

fn mk_bv8_lit(a: &mut HolArena, byte: u8) -> TermId {
    let n = mk_nat_const(a, u32::from(byte));
    mk_bv8_of_nat(a, n)
}

fn mk_bytes_lit(a: &mut HolArena, bytes: &[u8]) -> TermId {
    let b8 = ty_bv8(a);
    let mut acc = mk_nil(a, b8);
    for &byte in bytes.iter().rev() {
        let bv = mk_bv8_lit(a, byte);
        acc = mk_cons(a, b8, bv, acc);
    }
    acc
}

fn mk_rec_register_helper(
    a: &mut TheoryArena,
    ty_id: u32,
    abs_id: u32,
    rep_id: u32,
    mk_id: u32,
    proj_ids: &[u32],
    fields: &[TypeId],
) {
    a.type_arities.entry(ty_id).or_insert(0);
    let rec_ty = a.ty_app(ty_id, Vec::new());
    let mut rep_ty = fields[fields.len() - 1];
    for &f in fields[..fields.len() - 1].iter().rev() {
        rep_ty = ty_pair(a, f, rep_ty);
    }
    let abs_ty = a.ty_fun(rep_ty, rec_ty);
    let rep_fn_ty = a.ty_fun(rec_ty, rep_ty);
    let mk_ty = ty_fun_many(a, fields, rec_ty);
    a.consts
        .entry(abs_id)
        .or_insert(ConstSig { ty_arity: 0, ty: abs_ty });
    a.consts
        .entry(rep_id)
        .or_insert(ConstSig { ty_arity: 0, ty: rep_fn_ty });
    a.consts
        .entry(mk_id)
        .or_insert(ConstSig { ty_arity: 0, ty: mk_ty });
    for (&pid, &fty) in proj_ids.iter().zip(fields.iter()) {
        let pty = a.ty_fun(rec_ty, fty);
        a.consts
            .entry(pid)
            .or_insert(ConstSig { ty_arity: 0, ty: pty });
    }
}

/// Register all `effects_v2` (`0x3030_xxxx` + `0x3034_0000..007F`) signatures in a `TheoryArena`.
pub fn register_effects_v2_sigs(a: &mut TheoryArena) {
    register_bv_sigs(a);

    let b = a.ty_bool();
    let nat = ty_nat(a);
    let b8 = ty_bv8(a);
    let b32 = ty_bv32(a);
    let b64 = ty_bv64(a);
    let bytes = ty_bytes(a);

    // Monomorphic records in 0x3030_xxxx
    mk_rec_register_helper(
        a,
        TY_EFF_REQ,
        C_ABS_EFF_REQ,
        C_REP_EFF_REQ,
        C_MK_EFF_REQ,
        &[
            C_EFF_REQ_TAG,
            C_EFF_REQ_ARG0,
            C_EFF_REQ_ARG1,
            C_EFF_REQ_ARG2,
            C_EFF_REQ_PAYLOAD,
        ],
        &[b8, b64, b64, b32, bytes],
    );
    mk_rec_register_helper(
        a,
        TY_EFF_REPLY,
        C_ABS_EFF_REPLY,
        C_REP_EFF_REPLY,
        C_MK_EFF_REPLY,
        &[
            C_EFF_REPLY_TAG,
            C_EFF_REPLY_VAL0,
            C_EFF_REPLY_VAL1,
            C_EFF_REPLY_DATA,
        ],
        &[b8, b64, b32, bytes],
    );
    mk_rec_register_helper(
        a,
        TY_FAIL_EVENT,
        C_ABS_FAIL_EVENT,
        C_REP_FAIL_EVENT,
        C_MK_FAIL_EVENT,
        &[
            C_FAIL_STEP_IDX,
            C_FAIL_REQ_TAG,
            C_FAIL_ERR_CODE,
            C_FAIL_RAW_REPLY,
        ],
        &[b64, b8, b32, bytes],
    );

    // Monomorphic schema rows in 0x3034_0000..007F
    mk_rec_register_helper(
        a,
        TY_SYSCALL_ROW,
        C_ABS_SYSCALL_ROW,
        C_REP_SYSCALL_ROW,
        C_MK_SYSCALL_ROW,
        &[
            C_SYSCALL_NR,
            C_SYSCALL_REQ_TAG,
            C_SYSCALL_ARG_COUNT,
            C_SYSCALL_FLAGS,
        ],
        &[b64, b8, b8, b32],
    );
    mk_rec_register_helper(
        a,
        TY_ABI_ROW,
        C_ABS_ABI_ROW,
        C_REP_ABI_ROW,
        C_MK_ABI_ROW,
        &[C_ABI_SYM_ID, C_ABI_REQ_TAG, C_ABI_ARG_COUNT, C_ABI_FLAGS],
        &[b32, b8, b8, b32],
    );
    mk_rec_register_helper(
        a,
        TY_WEB_API_ROW,
        C_ABS_WEB_API_ROW,
        C_REP_WEB_API_ROW,
        C_MK_WEB_API_ROW,
        &[
            C_WEB_API_ID,
            C_WEB_API_REQ_TAG,
            C_WEB_API_ALLOWED,
            C_WEB_API_FLAGS,
        ],
        &[b32, b8, b, b32],
    );
    mk_rec_register_helper(
        a,
        TY_WGSL_OP_ROW,
        C_ABS_WGSL_OP_ROW,
        C_REP_WGSL_OP_ROW,
        C_MK_WGSL_OP_ROW,
        &[
            C_WGSL_OP_ID,
            C_WGSL_OP_ARITY,
            C_WGSL_OP_DET_OK,
            C_WGSL_OP_FLAGS,
        ],
        &[b32, b8, b, b32],
    );
    mk_rec_register_helper(
        a,
        TY_GPU_DISPATCH_OP_ROW,
        C_ABS_GPU_DISPATCH_OP_ROW,
        C_REP_GPU_DISPATCH_OP_ROW,
        C_MK_GPU_DISPATCH_OP_ROW,
        &[
            C_GPU_DISPATCH_OP_ID,
            C_GPU_DISPATCH_REQ_TAG,
            C_GPU_DISPATCH_BARRIER_MASK,
            C_GPU_DISPATCH_FLAGS,
        ],
        &[b32, b8, b32, b32],
    );
    mk_rec_register_helper(
        a,
        TY_DET_PAR_HOOK,
        C_ABS_DET_PAR_HOOK,
        C_REP_DET_PAR_HOOK,
        C_MK_DET_PAR_HOOK,
        &[
            C_DET_PAR_HOOK_ID,
            C_DET_PAR_WG_SIZE,
            C_DET_PAR_MAX_ELEMS,
            C_DET_PAR_DETERMINISTIC,
        ],
        &[b32, b32, b64, b],
    );

    // Table & BytesTree schema constructors (0x3034_0010..0014)
    let ta = a.ty_var(0);
    let list_a = ty_list(a, ta);
    let tbl_leaf_ty = a.ty_fun(ta, list_a);
    let tbl_node_ty = ty_fun_many(a, &[list_a, list_a], list_a);
    a.consts.entry(C_TBL_LEAF).or_insert(ConstSig {
        ty_arity: 1,
        ty: tbl_leaf_ty,
    });
    a.consts.entry(C_TBL_NODE).or_insert(ConstSig {
        ty_arity: 1,
        ty: tbl_node_ty,
    });
    a.consts.entry(C_TBL_EMPTY).or_insert(ConstSig {
        ty_arity: 1,
        ty: list_a,
    });
    let bt_leaf_ty = a.ty_fun(b8, bytes);
    let bt_node_ty = ty_fun_many(a, &[bytes, bytes], bytes);
    a.consts.entry(C_BYTES_TREE_LEAF).or_insert(ConstSig {
        ty_arity: 0,
        ty: bt_leaf_ty,
    });
    a.consts.entry(C_BYTES_TREE_NODE).or_insert(ConstSig {
        ty_arity: 0,
        ty: bt_node_ty,
    });

    // 28 EffectReq tag constants & constructors
    let req_ty = ty_eff_req(a);
    let req_ctor_ty = ty_fun_many(a, &[b64, b64, b32, bytes], req_ty);
    for &(tag_id, ctor_id, _) in ALL_EFFECT_REQ_TAGS {
        a.consts
            .entry(tag_id)
            .or_insert(ConstSig { ty_arity: 0, ty: b8 });
        a.consts.entry(ctor_id).or_insert(ConstSig {
            ty_arity: 0,
            ty: req_ctor_ty,
        });
    }
    a.consts
        .entry(C_PROC_SPAWN_HOLW_SEED)
        .or_insert(ConstSig { ty_arity: 0, ty: b64 });
    a.consts
        .entry(C_PROC_SPAWN_LAUNCHER)
        .or_insert(ConstSig { ty_arity: 0, ty: b64 });

    // EffectReply constructors
    let rep_ty = ty_eff_reply(a);
    let rep_ctor_ty = ty_fun_many(a, &[b64, b32, bytes], rep_ty);
    for cid in [
        C_REPLY_OK,
        C_REPLY_ERR,
        C_REPLY_FD,
        C_REPLY_BYTES,
        C_REPLY_COUNT,
        C_REPLY_COUNT64,
        C_REPLY_STAT,
        C_REPLY_ADDR,
        C_REPLY_PROC,
        C_REPLY_OPT_BYTES,
        C_REPLY_GPU_BUF,
    ] {
        a.consts.entry(cid).or_insert(ConstSig {
            ty_arity: 0,
            ty: rep_ctor_ty,
        });
    }

    // Domain tag bytes
    a.consts.entry(C_FAIL_TRACE_DOMAIN_TAG).or_insert(ConstSig {
        ty_arity: 0,
        ty: bytes,
    });

    // Polymorphic StepRes ('0 = s, '1 = req, '2 = ret)
    let ts = a.ty_var(0);
    let treq = a.ty_var(1);
    let tret = a.ty_var(2);
    let tres = ty_step_res(a, ts, treq, tret);
    let fe = ty_fail_event(a);
    let step_ret_ty = a.ty_fun(tret, tres);
    let step_req_ty = ty_fun_many(a, &[ts, treq], tres);
    let step_tau_ty = a.ty_fun(ts, tres);
    let step_fault_ty = a.ty_fun(fe, tres);
    a.consts.entry(C_STEP_RET).or_insert(ConstSig {
        ty_arity: 3,
        ty: step_ret_ty,
    });
    a.consts.entry(C_STEP_REQ).or_insert(ConstSig {
        ty_arity: 3,
        ty: step_req_ty,
    });
    a.consts.entry(C_STEP_TAU).or_insert(ConstSig {
        ty_arity: 3,
        ty: step_tau_ty,
    });
    a.consts.entry(C_STEP_FAULT).or_insert(ConstSig {
        ty_arity: 3,
        ty: step_fault_ty,
    });

    let tout = a.ty_var(3);
    let f_ret = a.ty_fun(tret, tout);
    let f_req = ty_fun_many(a, &[ts, treq], tout);
    let f_tau = a.ty_fun(ts, tout);
    let f_fault = a.ty_fun(fe, tout);
    let step_case_ty = ty_fun_many(a, &[tres, f_ret, f_req, f_tau, f_fault], tout);
    a.consts.entry(C_STEP_RES_CASE).or_insert(ConstSig {
        ty_arity: 4,
        ty: step_case_ty,
    });

    let ts2 = a.ty_var(3);
    let tres2 = ty_step_res(a, ts2, treq, tret);
    let map_fn = a.ty_fun(ts, ts2);
    let map_state_ty = ty_fun_many(a, &[map_fn, tres], tres2);
    a.consts.entry(C_STEP_RES_MAP_STATE).or_insert(ConstSig {
        ty_arity: 4,
        ty: map_state_ty,
    });

    // Polymorphic TraceEvent ('0 = req, '1 = rep, '2 = ret)
    let ev_req = a.ty_var(0);
    let ev_rep = a.ty_var(1);
    let ev_ret = a.ty_var(2);
    let tev = ty_trace_event(a, ev_req, ev_rep, ev_ret);
    let ev_io_ty = ty_fun_many(a, &[ev_req, ev_rep], tev);
    let ev_ret_ty = a.ty_fun(ev_ret, tev);
    let ev_fail_ty = ty_fun_many(a, &[fe, bytes], tev);
    a.consts.entry(C_EV_IO).or_insert(ConstSig {
        ty_arity: 3,
        ty: ev_io_ty,
    });
    a.consts.entry(C_EV_CRASH).or_insert(ConstSig {
        ty_arity: 3,
        ty: tev,
    });
    a.consts.entry(C_EV_RETURN).or_insert(ConstSig {
        ty_arity: 3,
        ty: ev_ret_ty,
    });
    a.consts.entry(C_EV_FAIL_CLOSED).or_insert(ConstSig {
        ty_arity: 3,
        ty: ev_fail_ty,
    });

    // Polymorphic ITree ('0 = s, '1 = req, '2 = rep, '3 = ret)
    let is = a.ty_var(0);
    let ireq = a.ty_var(1);
    let irep = a.ty_var(2);
    let iret = a.ty_var(3);
    let titree = ty_itree(a, is, ireq, irep, iret);
    let irec_ty = a.ty_fun(is, is);
    let iopt_rep = ty_option(a, irep);
    let isres = ty_step_res(a, is, ireq, iret);
    let istep_ty = ty_fun_many(a, &[is, iopt_rep], isres);
    let mk_itree_ty = ty_fun_many(a, &[is, irec_ty, istep_ty], titree);
    let init_ty = a.ty_fun(titree, is);
    let recover_ty = a.ty_fun(titree, irec_ty);
    let step_proj_ty = a.ty_fun(titree, istep_ty);
    a.consts.entry(C_MK_ITREE).or_insert(ConstSig {
        ty_arity: 4,
        ty: mk_itree_ty,
    });
    a.consts.entry(C_ITREE_INIT).or_insert(ConstSig {
        ty_arity: 4,
        ty: init_ty,
    });
    a.consts.entry(C_ITREE_RECOVER).or_insert(ConstSig {
        ty_arity: 4,
        ty: recover_ty,
    });
    a.consts.entry(C_ITREE_STEP).or_insert(ConstSig {
        ty_arity: 4,
        ty: step_proj_ty,
    });

    // Polymorphic EffectSig ('0 = req, '1 = rep)
    let sreq = a.ty_var(0);
    let srep = a.ty_var(1);
    let tsig = ty_eff_sig(a, sreq, srep);
    let tag_of_ty = a.ty_fun(sreq, b8);
    let vreq_ty = a.ty_fun(sreq, b);
    let vrep_ty = ty_fun_many(a, &[sreq, srep], b);
    let mk_sig_ty = ty_fun_many(a, &[tag_of_ty, vreq_ty, vrep_ty], tsig);
    let proj_tag_ty = a.ty_fun(tsig, tag_of_ty);
    let proj_vreq_ty = a.ty_fun(tsig, vreq_ty);
    let proj_vrep_ty = a.ty_fun(tsig, vrep_ty);
    a.consts.entry(C_MK_EFF_SIG).or_insert(ConstSig {
        ty_arity: 2,
        ty: mk_sig_ty,
    });
    a.consts.entry(C_SIG_TAG_OF).or_insert(ConstSig {
        ty_arity: 2,
        ty: proj_tag_ty,
    });
    a.consts.entry(C_SIG_VALID_REQ).or_insert(ConstSig {
        ty_arity: 2,
        ty: proj_vreq_ty,
    });
    a.consts.entry(C_SIG_VALID_REPLY).or_insert(ConstSig {
        ty_arity: 2,
        ty: proj_vrep_ty,
    });

    // Polymorphic Handler ('0 = w, '1 = req, '2 = rep)
    let hw = a.ty_var(0);
    let hreq = a.ty_var(1);
    let hrep = a.ty_var(2);
    let th = ty_handler(a, hw, hreq, hrep);
    let hstep_ty = ty_fun_many(a, &[hw, hreq, hrep, hw], b);
    let hcrash_ty = ty_fun_many(a, &[hw, hw], b);
    let mk_h_ty = ty_fun_many(a, &[hstep_ty, hcrash_ty], th);
    let proj_hstep_ty = a.ty_fun(th, hstep_ty);
    let proj_hcrash_ty = a.ty_fun(th, hcrash_ty);
    a.consts.entry(C_MK_HANDLER).or_insert(ConstSig {
        ty_arity: 3,
        ty: mk_h_ty,
    });
    a.consts.entry(C_HANDLER_STEP).or_insert(ConstSig {
        ty_arity: 3,
        ty: proj_hstep_ty,
    });
    a.consts.entry(C_HANDLER_CRASH).or_insert(ConstSig {
        ty_arity: 3,
        ty: proj_hcrash_ty,
    });

    // 5-clause ITreeExec ('0=s, '1=req, '2=rep, '3=ret, '4=w)
    let ew = a.ty_var(4);
    let esig = ty_eff_sig(a, ireq, irep);
    let eh = ty_handler(a, ew, ireq, irep);
    let etr = ty_trace(a, ireq, irep, iret);
    let exec_ty = ty_fun_many(a, &[esig, eh, titree, nat, is, iopt_rep, ew, etr, is, ew], b);
    a.consts.entry(C_ITREE_EXEC).or_insert(ConstSig {
        ty_arity: 5,
        ty: exec_ty,
    });

    // ITreeTraceOf ('0=s, '1=req, '2=rep, '3=ret, '4=w)
    let trace_of_ty = ty_fun_many(a, &[esig, eh, titree, ew, etr], b);
    a.consts.entry(C_ITREE_TRACE_OF).or_insert(ConstSig {
        ty_arity: 5,
        ty: trace_of_ty,
    });

    // ITreeTraceEquiv & ITreeRefines & ITreeQuotRefines ('0=s1, '1=s2, '2=req, '3=rep, '4=ret, '5=w)
    let s1 = a.ty_var(0);
    let s2 = a.ty_var(1);
    let qreq = a.ty_var(2);
    let qrep = a.ty_var(3);
    let qret = a.ty_var(4);
    let qw = a.ty_var(5);
    let qsig = ty_eff_sig(a, qreq, qrep);
    let qh = ty_handler(a, qw, qreq, qrep);
    let m1_ty = ty_itree(a, s1, qreq, qrep, qret);
    let m2_ty = ty_itree(a, s2, qreq, qrep, qret);
    let qtr = ty_trace(a, qreq, qrep, qret);
    let equiv_ty = ty_fun_many(a, &[qsig, qh, m1_ty, m2_ty, qw], b);
    let quot_rel_ty = ty_fun_many(a, &[qtr, qtr], b);
    let quot_ty = ty_fun_many(a, &[qsig, qh, quot_rel_ty, m1_ty, m2_ty, qw], b);
    a.consts.entry(C_ITREE_TRACE_EQUIV).or_insert(ConstSig {
        ty_arity: 6,
        ty: equiv_ty,
    });
    a.consts.entry(C_ITREE_REFINES).or_insert(ConstSig {
        ty_arity: 6,
        ty: equiv_ty,
    });
    a.consts.entry(C_ITREE_QUOT_REFINES).or_insert(ConstSig {
        ty_arity: 6,
        ty: quot_ty,
    });

    // ITreeSafe ('0=s, '1=req, '2=rep, '3=ret, '4=w)
    let safe_pred_ty = a.ty_fun(etr, b);
    let safe_ty = ty_fun_many(a, &[esig, eh, titree, ew, safe_pred_ty], b);
    a.consts.entry(C_ITREE_SAFE).or_insert(ConstSig {
        ty_arity: 5,
        ty: safe_ty,
    });

    // HandlerSimulates ('0=w_os, '1=w_abs, '2=req, '3=rep)
    let w_os = a.ty_var(0);
    let w_abs = a.ty_var(1);
    let hs_req = a.ty_var(2);
    let hs_rep = a.ty_var(3);
    let r_w_ty = ty_fun_many(a, &[w_os, w_abs], b);
    let h_os_ty = ty_handler(a, w_os, hs_req, hs_rep);
    let h_abs_ty = ty_handler(a, w_abs, hs_req, hs_rep);
    let hsim_ty = ty_fun_many(a, &[r_w_ty, h_os_ty, h_abs_ty], b);
    a.consts.entry(C_HANDLER_SIMULATES).or_insert(ConstSig {
        ty_arity: 4,
        ty: hsim_ty,
    });

    // ITreeFwdSim ('0=s1, '1=s2, '2=req, '3=rep, '4=ret)
    let r_s_ty = ty_fun_many(a, &[s1, s2], b);
    let fsim_ty = ty_fun_many(a, &[r_s_ty, m1_ty, m2_ty], b);
    a.consts.entry(C_ITREE_FWD_SIM).or_insert(ConstSig {
        ty_arity: 5,
        ty: fsim_ty,
    });

    // ClosedEffects ('0=s, '1=req, '2=rep, '3=ret)
    let allow_ty = a.ty_fun(ireq, b);
    let closed_ty = ty_fun_many(a, &[allow_ty, titree], b);
    a.consts.entry(C_CLOSED_EFFECTS).or_insert(ConstSig {
        ty_arity: 4,
        ty: closed_ty,
    });

    // MineAllowPred : EffectReq -> bool
    let mine_allow_ty = a.ty_fun(req_ty, b);
    a.consts.entry(C_MINE_ALLOW_PRED).or_insert(ConstSig {
        ty_arity: 0,
        ty: mine_allow_ty,
    });

    // FailClosedExternal ('0=s, '1=req, '2=rep, '3=ret, '4=w)
    let fc_ty = ty_fun_many(a, &[esig, eh, titree], b);
    a.consts.entry(C_FAIL_CLOSED_EXTERNAL).or_insert(ConstSig {
        ty_arity: 5,
        ty: fc_ty,
    });

    // ITree combinators:
    let u = ty_unit(a);
    let r_req = a.ty_var(0);
    let r_rep = a.ty_var(1);
    let r_ret = a.ty_var(2);
    let ret_itree = ty_itree(a, u, r_req, r_rep, r_ret);
    let itree_ret_ty = a.ty_fun(r_ret, ret_itree);
    a.consts.entry(C_ITREE_RET).or_insert(ConstSig {
        ty_arity: 3,
        ty: itree_ret_ty,
    });

    let b_s1 = a.ty_var(0);
    let b_s2 = a.ty_var(1);
    let b_req = a.ty_var(2);
    let b_rep = a.ty_var(3);
    let b_a = a.ty_var(4);
    let b_b = a.ty_var(5);
    let bm1 = ty_itree(a, b_s1, b_req, b_rep, b_a);
    let bm2 = ty_itree(a, b_s2, b_req, b_rep, b_b);
    let bk = a.ty_fun(b_a, bm2);
    let b_a_s2 = ty_pair(a, b_a, b_s2);
    let b_st = ty_sum(a, b_s1, b_a_s2);
    let b_res = ty_itree(a, b_st, b_req, b_rep, b_b);
    let itree_bind_ty = ty_fun_many(a, &[bm1, bk], b_res);
    a.consts.entry(C_ITREE_BIND).or_insert(ConstSig {
        ty_arity: 6,
        ty: itree_bind_ty,
    });

    let pw = ty_pair(a, irep, ew);
    let h_det_step = ty_fun_many(a, &[ew, ireq], pw);
    let h_det_crash = a.ty_fun(ew, ew);
    let h_st = ty_pair(a, is, ew);
    let h_res = ty_itree(a, h_st, ireq, irep, iret);
    let itree_handle_ty = ty_fun_many(a, &[h_det_step, h_det_crash, ew, titree], h_res);
    a.consts.entry(C_ITREE_HANDLE).or_insert(ConstSig {
        ty_arity: 5,
        ty: itree_handle_ty,
    });

    let run_out = ty_pair(a, etr, h_st);
    let itree_run_n_ty = ty_fun_many(a, &[nat, titree, h_det_step, is, iopt_rep, ew], run_out);
    a.consts.entry(C_ITREE_RUN_N).or_insert(ConstSig {
        ty_arity: 5,
        ty: itree_run_n_ty,
    });
}

fn def_and_unfold(
    core: &mut Core,
    const_id: u32,
    ty_arity: u16,
    arg_tys_fn: impl Fn(&mut HolArena) -> Vec<TypeId>,
    build_rhs: impl Fn(&mut HolArena) -> Result<TermId, CombError>,
) -> Result<(Hash, Hash), CombError> {
    let def_hash = admit_def_const_safe(
        core,
        const_id,
        ty_arity,
        register_effects_v2_sigs,
        &build_rhs,
    )?;
    let unfold_hash = admit_unfold_safe(
        core,
        const_id,
        ty_arity,
        def_hash,
        arg_tys_fn,
        register_effects_v2_sigs,
        &build_rhs,
    )?;
    Ok((def_hash, unfold_hash))
}

// ============================================================================
// Admitted Hash Catalog
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectsV2Hashes {
    pub bv: BvTheoryHashes,

    // Monomorphic DefType records
    pub eff_req_rec: RecordDefTypeHashes,
    pub eff_reply_rec: RecordDefTypeHashes,
    pub fail_event_rec: RecordDefTypeHashes,

    // Shared balanced `.hol` schema records (`0x3034_0000..007F`)
    pub tbl_leaf_def: Hash,
    pub tbl_leaf_unfold: Hash,
    pub tbl_node_def: Hash,
    pub tbl_node_unfold: Hash,
    pub tbl_empty_def: Hash,
    pub bytes_tree_leaf_def: Hash,
    pub bytes_tree_leaf_unfold: Hash,
    pub bytes_tree_node_def: Hash,
    pub bytes_tree_node_unfold: Hash,
    pub syscall_row_rec: RecordDefTypeHashes,
    pub abi_row_rec: RecordDefTypeHashes,
    pub web_api_row_rec: RecordDefTypeHashes,
    pub wgsl_op_row_rec: RecordDefTypeHashes,
    pub gpu_dispatch_op_row_rec: RecordDefTypeHashes,
    pub det_par_hook_rec: RecordDefTypeHashes,

    // All 28 EffectReq tags & constructors
    pub req_tag_defs: Vec<(u32, Hash)>,
    pub req_ctor_defs: Vec<(u32, Hash)>,
    pub proc_spawn_holw_seed_def: Hash,
    pub proc_spawn_launcher_def: Hash,
    pub reply_ctor_defs: Vec<(u32, Hash)>,
    pub fail_trace_domain_tag_def: Hash,

    // Polymorphic StepRes / TraceEvent / ITree / EffectSig / Handler definitions
    pub step_ret_def: Hash,
    pub step_ret_unfold: Hash,
    pub step_req_def: Hash,
    pub step_req_unfold: Hash,
    pub step_tau_def: Hash,
    pub step_tau_unfold: Hash,
    pub step_fault_def: Hash,
    pub step_fault_unfold: Hash,
    pub step_res_case_def: Hash,
    pub step_res_case_unfold: Hash,
    pub step_res_map_state_def: Hash,
    pub step_res_map_state_unfold: Hash,

    pub ev_io_def: Hash,
    pub ev_io_unfold: Hash,
    pub ev_crash_def: Hash,
    pub ev_return_def: Hash,
    pub ev_return_unfold: Hash,
    pub ev_fail_closed_def: Hash,
    pub ev_fail_closed_unfold: Hash,

    pub mk_itree_def: Hash,
    pub mk_itree_unfold: Hash,
    pub itree_init_def: Hash,
    pub itree_init_unfold: Hash,
    pub itree_recover_def: Hash,
    pub itree_recover_unfold: Hash,
    pub itree_step_def: Hash,
    pub itree_step_unfold: Hash,

    pub mk_eff_sig_def: Hash,
    pub mk_eff_sig_unfold: Hash,
    pub sig_tag_of_def: Hash,
    pub sig_tag_of_unfold: Hash,
    pub sig_valid_req_def: Hash,
    pub sig_valid_req_unfold: Hash,
    pub sig_valid_reply_def: Hash,
    pub sig_valid_reply_unfold: Hash,

    pub mk_handler_def: Hash,
    pub mk_handler_unfold: Hash,
    pub handler_step_def: Hash,
    pub handler_step_unfold: Hash,
    pub handler_crash_def: Hash,
    pub handler_crash_unfold: Hash,

    // 5-clause ITreeExec & semantic predicates
    pub itree_exec_def: Hash,
    pub itree_exec_unfold: Hash,
    pub itree_trace_of_def: Hash,
    pub itree_trace_of_unfold: Hash,
    pub itree_trace_equiv_def: Hash,
    pub itree_trace_equiv_unfold: Hash,
    pub itree_refines_def: Hash,
    pub itree_refines_unfold: Hash,
    pub itree_quot_refines_def: Hash,
    pub itree_quot_refines_unfold: Hash,
    pub itree_safe_def: Hash,
    pub itree_safe_unfold: Hash,
    pub handler_simulates_def: Hash,
    pub handler_simulates_unfold: Hash,
    pub itree_fwd_sim_def: Hash,
    pub itree_fwd_sim_unfold: Hash,
    pub closed_effects_def: Hash,
    pub closed_effects_unfold: Hash,
    pub mine_allow_pred_def: Hash,
    pub mine_allow_pred_unfold: Hash,
    pub fail_closed_external_def: Hash,
    pub fail_closed_external_unfold: Hash,

    // Combinators
    pub itree_ret_def: Hash,
    pub itree_ret_unfold: Hash,
    pub itree_bind_def: Hash,
    pub itree_bind_unfold: Hash,
    pub itree_handle_def: Hash,
    pub itree_handle_unfold: Hash,
    pub itree_run_n_def: Hash,
    pub itree_run_n_unfold: Hash,

    // Core reduction lemmas
    pub step_res_case_ret: Hash,
    pub step_res_case_req: Hash,
    pub step_res_case_tau: Hash,
    pub step_res_case_fault: Hash,
    pub step_res_cases: Hash,
    pub step_res_map_state_ret: Hash,
    pub step_res_map_state_req: Hash,
    pub step_res_map_state_tau: Hash,
    pub step_res_map_state_fault: Hash,
    pub itree_init_mk: Hash,
    pub itree_recover_mk: Hash,
    pub itree_step_mk: Hash,
    pub itree_exec_zero: Hash,
    pub itree_exec_suc: Hash,

    // Preorder, quotient & simulation laws
    pub itree_refines_refl: Hash,
    pub itree_refines_trans: Hash,
    pub itree_refines_preserves_safety: Hash,
    pub itree_exact_implies_quotient: Hash,
    pub itree_refines_antisym_equiv: Hash,
    pub itree_sim_exec: Hash,
    pub itree_sim_implies_trace_refines: Hash,

    // Cross-OS handler portability, capability composition & fail-closed laws
    pub itree_handler_sim_exec: Hash,
    pub itree_handler_refines_compose: Hash,
    pub closed_effects_compose: Hash,
    pub mine_blocks_fs_write: Hash,
    pub mine_blocks_proc_spawn_launcher: Hash,
    pub fail_closed_preserves_committed_state: Hash,

    // Monad laws (up to ITreeTraceEquiv)
    pub itree_bind_ret_right: Hash,
    pub itree_bind_ret_left: Hash,
    pub itree_bind_assoc: Hash,
}

impl EffectsV2Hashes {
    /// All primary admitted theorems & laws for `effects_v2` (excluding low-level def hashes).
    pub fn theorem_hashes(&self) -> Vec<Hash> {
        vec![
            self.step_res_case_ret,
            self.step_res_case_req,
            self.step_res_case_tau,
            self.step_res_case_fault,
            self.step_res_cases,
            self.step_res_map_state_ret,
            self.step_res_map_state_req,
            self.step_res_map_state_tau,
            self.step_res_map_state_fault,
            self.itree_init_mk,
            self.itree_recover_mk,
            self.itree_step_mk,
            self.itree_exec_zero,
            self.itree_exec_suc,
            self.itree_refines_refl,
            self.itree_refines_trans,
            self.itree_refines_preserves_safety,
            self.itree_exact_implies_quotient,
            self.itree_refines_antisym_equiv,
            self.itree_sim_exec,
            self.itree_sim_implies_trace_refines,
            self.itree_handler_sim_exec,
            self.itree_handler_refines_compose,
            self.closed_effects_compose,
            self.mine_blocks_fs_write,
            self.mine_blocks_proc_spawn_launcher,
            self.fail_closed_preserves_committed_state,
            self.itree_bind_ret_right,
            self.itree_bind_ret_left,
            self.itree_bind_assoc,
        ]
    }
}

// ============================================================================
// Admission Entry Points (Part 1: Definitions & Balanced Table Schemas)
// ============================================================================

pub fn admit_effects_v2_theory(core: &mut Core) -> Result<EffectsV2Hashes, CombError> {
    let bv = admit_bv_theory(core)?;
    admit_effects_v2_theory_with_bv(core, bv)
}

pub fn admit_effects_v2_theory_with_bv(
    core: &mut Core,
    bv: BvTheoryHashes,
) -> Result<EffectsV2Hashes, CombError> {
    let pc: &ProofCombinatorHashes = &bv.pc;
    let l = &pc.na.nl.logic;

    // 1. Monomorphic records in 0x3030_xxxx
    let eff_req_rec = admit_record_def_type(
        core,
        l,
        TY_EFF_REQ,
        C_ABS_EFF_REQ,
        C_REP_EFF_REQ,
        C_MK_EFF_REQ,
        &[
            C_EFF_REQ_TAG,
            C_EFF_REQ_ARG0,
            C_EFF_REQ_ARG1,
            C_EFF_REQ_ARG2,
            C_EFF_REQ_PAYLOAD,
        ],
        register_bv_sigs,
        |a| vec![ty_bv8(a), ty_bv64(a), ty_bv64(a), ty_bv32(a), ty_bytes(a)],
    )?;

    let eff_reply_rec = admit_record_def_type(
        core,
        l,
        TY_EFF_REPLY,
        C_ABS_EFF_REPLY,
        C_REP_EFF_REPLY,
        C_MK_EFF_REPLY,
        &[
            C_EFF_REPLY_TAG,
            C_EFF_REPLY_VAL0,
            C_EFF_REPLY_VAL1,
            C_EFF_REPLY_DATA,
        ],
        register_bv_sigs,
        |a| vec![ty_bv8(a), ty_bv64(a), ty_bv32(a), ty_bytes(a)],
    )?;

    let fail_event_rec = admit_record_def_type(
        core,
        l,
        TY_FAIL_EVENT,
        C_ABS_FAIL_EVENT,
        C_REP_FAIL_EVENT,
        C_MK_FAIL_EVENT,
        &[
            C_FAIL_STEP_IDX,
            C_FAIL_REQ_TAG,
            C_FAIL_ERR_CODE,
            C_FAIL_RAW_REPLY,
        ],
        register_bv_sigs,
        |a| vec![ty_bv64(a), ty_bv8(a), ty_bv32(a), ty_bytes(a)],
    )?;

    // 2. Balanced `.hol` table & BytesTree constructors (`0x3034_0010..0014`)
    let (tbl_leaf_def, tbl_leaf_unfold) = def_and_unfold(
        core,
        C_TBL_LEAF,
        1,
        |a| vec![a.ty_var(0)],
        |a| {
            let ta = a.ty_var(0);
            let x = a.mk_fvar(0, ta);
            let nil = mk_nil(a, ta);
            let body = mk_cons(a, ta, x, nil);
            Ok(mk_lam(a, 0, ta, body))
        },
    )?;

    let (tbl_node_def, tbl_node_unfold) = def_and_unfold(
        core,
        C_TBL_NODE,
        1,
        |a| {
            let ta = a.ty_var(0);
            let la = ty_list(a, ta);
            vec![la, la]
        },
        |a| {
            let ta = a.ty_var(0);
            let la = ty_list(a, ta);
            let left = a.mk_fvar(0, la);
            let right = a.mk_fvar(1, la);
            let body = mk_append(a, ta, left, right);
            Ok(mk_lam_many(a, &[(0, la), (1, la)], body))
        },
    )?;

    let tbl_empty_def =
        admit_def_const_safe(core, C_TBL_EMPTY, 1, register_effects_v2_sigs, |a| {
            let ta = a.ty_var(0);
            Ok(mk_nil(a, ta))
        })?;

    let (bytes_tree_leaf_def, bytes_tree_leaf_unfold) = def_and_unfold(
        core,
        C_BYTES_TREE_LEAF,
        0,
        |a| vec![ty_bv8(a)],
        |a| {
            let b8 = ty_bv8(a);
            let x = a.mk_fvar(0, b8);
            let nil = mk_nil(a, b8);
            let body = mk_cons(a, b8, x, nil);
            Ok(mk_lam(a, 0, b8, body))
        },
    )?;

    let (bytes_tree_node_def, bytes_tree_node_unfold) = def_and_unfold(
        core,
        C_BYTES_TREE_NODE,
        0,
        |a| {
            let bytes = ty_bytes(a);
            vec![bytes, bytes]
        },
        |a| {
            let b8 = ty_bv8(a);
            let bytes = ty_list(a, b8);
            let left = a.mk_fvar(0, bytes);
            let right = a.mk_fvar(1, bytes);
            let body = mk_append(a, b8, left, right);
            Ok(mk_lam_many(a, &[(0, bytes), (1, bytes)], body))
        },
    )?;

    // 3. Monomorphic schema row records (`0x3034_0021..0030`)
    let syscall_row_rec = admit_record_def_type(
        core,
        l,
        TY_SYSCALL_ROW,
        C_ABS_SYSCALL_ROW,
        C_REP_SYSCALL_ROW,
        C_MK_SYSCALL_ROW,
        &[
            C_SYSCALL_NR,
            C_SYSCALL_REQ_TAG,
            C_SYSCALL_ARG_COUNT,
            C_SYSCALL_FLAGS,
        ],
        register_bv_sigs,
        |a| vec![ty_bv64(a), ty_bv8(a), ty_bv8(a), ty_bv32(a)],
    )?;

    let abi_row_rec = admit_record_def_type(
        core,
        l,
        TY_ABI_ROW,
        C_ABS_ABI_ROW,
        C_REP_ABI_ROW,
        C_MK_ABI_ROW,
        &[C_ABI_SYM_ID, C_ABI_REQ_TAG, C_ABI_ARG_COUNT, C_ABI_FLAGS],
        register_bv_sigs,
        |a| vec![ty_bv32(a), ty_bv8(a), ty_bv8(a), ty_bv32(a)],
    )?;

    let web_api_row_rec = admit_record_def_type(
        core,
        l,
        TY_WEB_API_ROW,
        C_ABS_WEB_API_ROW,
        C_REP_WEB_API_ROW,
        C_MK_WEB_API_ROW,
        &[
            C_WEB_API_ID,
            C_WEB_API_REQ_TAG,
            C_WEB_API_ALLOWED,
            C_WEB_API_FLAGS,
        ],
        register_bv_sigs,
        |a| {
            let b = a.ty_bool();
            vec![ty_bv32(a), ty_bv8(a), b, ty_bv32(a)]
        },
    )?;

    let wgsl_op_row_rec = admit_record_def_type(
        core,
        l,
        TY_WGSL_OP_ROW,
        C_ABS_WGSL_OP_ROW,
        C_REP_WGSL_OP_ROW,
        C_MK_WGSL_OP_ROW,
        &[
            C_WGSL_OP_ID,
            C_WGSL_OP_ARITY,
            C_WGSL_OP_DET_OK,
            C_WGSL_OP_FLAGS,
        ],
        register_bv_sigs,
        |a| {
            let b = a.ty_bool();
            vec![ty_bv32(a), ty_bv8(a), b, ty_bv32(a)]
        },
    )?;

    let gpu_dispatch_op_row_rec = admit_record_def_type(
        core,
        l,
        TY_GPU_DISPATCH_OP_ROW,
        C_ABS_GPU_DISPATCH_OP_ROW,
        C_REP_GPU_DISPATCH_OP_ROW,
        C_MK_GPU_DISPATCH_OP_ROW,
        &[
            C_GPU_DISPATCH_OP_ID,
            C_GPU_DISPATCH_REQ_TAG,
            C_GPU_DISPATCH_BARRIER_MASK,
            C_GPU_DISPATCH_FLAGS,
        ],
        register_bv_sigs,
        |a| vec![ty_bv32(a), ty_bv8(a), ty_bv32(a), ty_bv32(a)],
    )?;

    let det_par_hook_rec = admit_record_def_type(
        core,
        l,
        TY_DET_PAR_HOOK,
        C_ABS_DET_PAR_HOOK,
        C_REP_DET_PAR_HOOK,
        C_MK_DET_PAR_HOOK,
        &[
            C_DET_PAR_HOOK_ID,
            C_DET_PAR_WG_SIZE,
            C_DET_PAR_MAX_ELEMS,
            C_DET_PAR_DETERMINISTIC,
        ],
        register_bv_sigs,
        |a| {
            let b = a.ty_bool();
            vec![ty_bv32(a), ty_bv32(a), ty_bv64(a), b]
        },
    )?;

    // 4. All 28 EffectReq tags & constructors
    let mut req_tag_defs = Vec::with_capacity(ALL_EFFECT_REQ_TAGS.len());
    let mut req_ctor_defs = Vec::with_capacity(ALL_EFFECT_REQ_TAGS.len());
    for &(tag_id, ctor_id, tag_byte) in ALL_EFFECT_REQ_TAGS {
        let th = admit_def_const_safe(core, tag_id, 0, register_effects_v2_sigs, move |a| {
            Ok(mk_bv8_lit(a, tag_byte))
        })?;
        req_tag_defs.push((tag_id, th));

        let ch = admit_def_const_safe(core, ctor_id, 0, register_effects_v2_sigs, move |a| {
            let b64 = ty_bv64(a);
            let b32 = ty_bv32(a);
            let bytes = ty_bytes(a);
            let a0 = a.mk_fvar(0, b64);
            let a1 = a.mk_fvar(1, b64);
            let a2 = a.mk_fvar(2, b32);
            let pl = a.mk_fvar(3, bytes);
            let tag = a.mk_const(tag_id, Vec::new());
            let mk = a.mk_const(C_MK_EFF_REQ, Vec::new());
            let body = mk_app_many(a, mk, &[tag, a0, a1, a2, pl]);
            Ok(mk_lam_many(
                a,
                &[(0, b64), (1, b64), (2, b32), (3, bytes)],
                body,
            ))
        })?;
        req_ctor_defs.push((ctor_id, ch));
    }

    let proc_spawn_holw_seed_def =
        admit_def_const_safe(core, C_PROC_SPAWN_HOLW_SEED, 0, register_effects_v2_sigs, |a| {
            let z = mk_nat_zero(a);
            Ok(mk_bv64_of_nat(a, z))
        })?;
    let proc_spawn_launcher_def =
        admit_def_const_safe(core, C_PROC_SPAWN_LAUNCHER, 0, register_effects_v2_sigs, |a| {
            let z = mk_nat_zero(a);
            let one = mk_nat_suc(a, z);
            Ok(mk_bv64_of_nat(a, one))
        })?;

    let reply_specs: &[(u32, u8)] = &[
        (C_REPLY_OK, 0x00),
        (C_REPLY_ERR, 0x01),
        (C_REPLY_FD, 0x02),
        (C_REPLY_BYTES, 0x03),
        (C_REPLY_COUNT, 0x04),
        (C_REPLY_COUNT64, 0x05),
        (C_REPLY_STAT, 0x06),
        (C_REPLY_ADDR, 0x07),
        (C_REPLY_PROC, 0x08),
        (C_REPLY_OPT_BYTES, 0x09),
        (C_REPLY_GPU_BUF, 0x0A),
    ];
    let mut reply_ctor_defs = Vec::with_capacity(reply_specs.len());
    for &(cid, tag_byte) in reply_specs {
        let ch = admit_def_const_safe(core, cid, 0, register_effects_v2_sigs, move |a| {
            let b64 = ty_bv64(a);
            let b32 = ty_bv32(a);
            let bytes = ty_bytes(a);
            let v0 = a.mk_fvar(0, b64);
            let v1 = a.mk_fvar(1, b32);
            let data = a.mk_fvar(2, bytes);
            let tag = mk_bv8_lit(a, tag_byte);
            let mk = a.mk_const(C_MK_EFF_REPLY, Vec::new());
            let body = mk_app_many(a, mk, &[tag, v0, v1, data]);
            Ok(mk_lam_many(a, &[(0, b64), (1, b32), (2, bytes)], body))
        })?;
        reply_ctor_defs.push((cid, ch));
    }

    let fail_trace_domain_tag_def = admit_def_const_safe(
        core,
        C_FAIL_TRACE_DOMAIN_TAG,
        0,
        register_effects_v2_sigs,
        |a| Ok(mk_bytes_lit(a, FAIL_TRACE_DOMAIN_BYTES)),
    )?;

    // 5. Polymorphic StepRes ('0=s, '1=req, '2=ret)
    let (step_ret_def, step_ret_unfold) = def_and_unfold(
        core,
        C_STEP_RET,
        3,
        |a| vec![a.ty_var(2)],
        |a| {
            let ts = a.ty_var(0);
            let treq = a.ty_var(1);
            let tret = a.ty_var(2);
            let fe = ty_fail_event(a);
            let req_p = ty_pair(a, ts, treq);
            let tau_f = ty_sum(a, ts, fe);
            let rest = ty_sum(a, req_p, tau_f);
            let r = a.mk_fvar(0, tret);
            let body = mk_inl(a, tret, rest, r);
            Ok(mk_lam(a, 0, tret, body))
        },
    )?;

    let (step_req_def, step_req_unfold) = def_and_unfold(
        core,
        C_STEP_REQ,
        3,
        |a| vec![a.ty_var(0), a.ty_var(1)],
        |a| {
            let ts = a.ty_var(0);
            let treq = a.ty_var(1);
            let tret = a.ty_var(2);
            let fe = ty_fail_event(a);
            let req_p = ty_pair(a, ts, treq);
            let tau_f = ty_sum(a, ts, fe);
            let rest = ty_sum(a, req_p, tau_f);
            let s = a.mk_fvar(0, ts);
            let req = a.mk_fvar(1, treq);
            let p = mk_pair(a, ts, treq, s, req);
            let inner = mk_inl(a, req_p, tau_f, p);
            let body = mk_inr(a, tret, rest, inner);
            Ok(mk_lam_many(a, &[(0, ts), (1, treq)], body))
        },
    )?;

    let (step_tau_def, step_tau_unfold) = def_and_unfold(
        core,
        C_STEP_TAU,
        3,
        |a| vec![a.ty_var(0)],
        |a| {
            let ts = a.ty_var(0);
            let treq = a.ty_var(1);
            let tret = a.ty_var(2);
            let fe = ty_fail_event(a);
            let req_p = ty_pair(a, ts, treq);
            let tau_f = ty_sum(a, ts, fe);
            let rest = ty_sum(a, req_p, tau_f);
            let s = a.mk_fvar(0, ts);
            let t1 = mk_inl(a, ts, fe, s);
            let t2 = mk_inr(a, req_p, tau_f, t1);
            let body = mk_inr(a, tret, rest, t2);
            Ok(mk_lam(a, 0, ts, body))
        },
    )?;

    let (step_fault_def, step_fault_unfold) = def_and_unfold(
        core,
        C_STEP_FAULT,
        3,
        |a| vec![ty_fail_event(a)],
        |a| {
            let ts = a.ty_var(0);
            let treq = a.ty_var(1);
            let tret = a.ty_var(2);
            let fe = ty_fail_event(a);
            let req_p = ty_pair(a, ts, treq);
            let tau_f = ty_sum(a, ts, fe);
            let rest = ty_sum(a, req_p, tau_f);
            let ev = a.mk_fvar(0, fe);
            let t1 = mk_inr(a, ts, fe, ev);
            let t2 = mk_inr(a, req_p, tau_f, t1);
            let body = mk_inr(a, tret, rest, t2);
            Ok(mk_lam(a, 0, fe, body))
        },
    )?;

    let (step_res_case_def, step_res_case_unfold) = def_and_unfold(
        core,
        C_STEP_RES_CASE,
        4,
        |a| {
            let ts = a.ty_var(0);
            let treq = a.ty_var(1);
            let tret = a.ty_var(2);
            let tout = a.ty_var(3);
            let fe = ty_fail_event(a);
            let tres = ty_step_res(a, ts, treq, tret);
            vec![
                tres,
                a.ty_fun(tret, tout),
                ty_fun_many(a, &[ts, treq], tout),
                a.ty_fun(ts, tout),
                a.ty_fun(fe, tout),
            ]
        },
        |a| {
            let ts = a.ty_var(0);
            let treq = a.ty_var(1);
            let tret = a.ty_var(2);
            let tout = a.ty_var(3);
            let fe = ty_fail_event(a);
            let req_p = ty_pair(a, ts, treq);
            let tau_f = ty_sum(a, ts, fe);
            let rest = ty_sum(a, req_p, tau_f);
            let tres = ty_sum(a, tret, rest);

            let f_ret_ty = a.ty_fun(tret, tout);
            let f_req_ty = ty_fun_many(a, &[ts, treq], tout);
            let f_tau_ty = a.ty_fun(ts, tout);
            let f_fault_ty = a.ty_fun(fe, tout);

            let sr = a.mk_fvar(0, tres);
            let f_ret = a.mk_fvar(1, f_ret_ty);
            let f_req = a.mk_fvar(2, f_req_ty);
            let f_tau = a.mk_fvar(3, f_tau_ty);
            let f_fault = a.mk_fvar(4, f_fault_ty);

            let p_var = a.mk_fvar(10, req_p);
            let p_fst = mk_fst(a, ts, treq, p_var);
            let p_snd = mk_snd(a, ts, treq, p_var);
            let app_req = mk_app2(a, f_req, p_fst, p_snd);
            let on_req_p = mk_lam(a, 10, req_p, app_req);

            let tf_var = a.mk_fvar(11, tau_f);
            let sc_tf = mk_sum_case(a, ts, fe, tout, tf_var, f_tau, f_fault);
            let on_tf = mk_lam(a, 11, tau_f, sc_tf);

            let r_var = a.mk_fvar(12, rest);
            let sc_rest = mk_sum_case(a, req_p, tau_f, tout, r_var, on_req_p, on_tf);
            let on_rest = mk_lam(a, 12, rest, sc_rest);

            let body = mk_sum_case(a, tret, rest, tout, sr, f_ret, on_rest);
            Ok(mk_lam_many(
                a,
                &[
                    (0, tres),
                    (1, f_ret_ty),
                    (2, f_req_ty),
                    (3, f_tau_ty),
                    (4, f_fault_ty),
                ],
                body,
            ))
        },
    )?;

    let (step_res_map_state_def, step_res_map_state_unfold) = def_and_unfold(
        core,
        C_STEP_RES_MAP_STATE,
        4,
        |a| {
            let ts1 = a.ty_var(0);
            let treq = a.ty_var(1);
            let tret = a.ty_var(2);
            let ts2 = a.ty_var(3);
            let tres1 = ty_step_res(a, ts1, treq, tret);
            vec![a.ty_fun(ts1, ts2), tres1]
        },
        |a| {
            let ts1 = a.ty_var(0);
            let treq = a.ty_var(1);
            let tret = a.ty_var(2);
            let ts2 = a.ty_var(3);
            let tres1 = ty_step_res(a, ts1, treq, tret);
            let tres2 = ty_step_res(a, ts2, treq, tret);
            let f_ty = a.ty_fun(ts1, ts2);
            let f = a.mk_fvar(0, f_ty);
            let sr = a.mk_fvar(1, tres1);

            let c_case = a.mk_const(C_STEP_RES_CASE, vec![ts1, treq, tret, tres2]);
            let c_ret2 = a.mk_const(C_STEP_RET, vec![ts2, treq, tret]);
            let c_req2 = a.mk_const(C_STEP_REQ, vec![ts2, treq, tret]);
            let c_tau2 = a.mk_const(C_STEP_TAU, vec![ts2, treq, tret]);
            let c_fault2 = a.mk_const(C_STEP_FAULT, vec![ts2, treq, tret]);

            let s1_v = a.mk_fvar(10, ts1);
            let q_v = a.mk_fvar(11, treq);
            let f_s1 = a.mk_app(f, s1_v);
            let req_body = mk_app2(a, c_req2, f_s1, q_v);
            let on_req = mk_lam_many(a, &[(10, ts1), (11, treq)], req_body);
            let tau_body = a.mk_app(c_tau2, f_s1);
            let on_tau = mk_lam(a, 10, ts1, tau_body);
            let body = mk_app_many(a, c_case, &[sr, c_ret2, on_req, on_tau, c_fault2]);
            Ok(mk_lam_many(a, &[(0, f_ty), (1, tres1)], body))
        },
    )?;

    // 6. Polymorphic TraceEvent ('0=req, '1=rep, '2=ret)
    let (ev_io_def, ev_io_unfold) = def_and_unfold(
        core,
        C_EV_IO,
        3,
        |a| vec![a.ty_var(0), a.ty_var(1)],
        |a| {
            let q = a.ty_var(0);
            let p = a.ty_var(1);
            let r = a.ty_var(2);
            let io_p = ty_pair(a, q, p);
            let fe = ty_fail_event(a);
            let bytes = ty_bytes(a);
            let fail_p = ty_pair(a, fe, bytes);
            let ret_fail = ty_sum(a, r, fail_p);
            let u = ty_unit(a);
            let rest = ty_sum(a, u, ret_fail);
            let req = a.mk_fvar(0, q);
            let rep = a.mk_fvar(1, p);
            let pr = mk_pair(a, q, p, req, rep);
            let body = mk_inl(a, io_p, rest, pr);
            Ok(mk_lam_many(a, &[(0, q), (1, p)], body))
        },
    )?;

    let ev_crash_def = admit_def_const_safe(core, C_EV_CRASH, 3, register_effects_v2_sigs, |a| {
        let q = a.ty_var(0);
        let p = a.ty_var(1);
        let r = a.ty_var(2);
        let io_p = ty_pair(a, q, p);
        let fe = ty_fail_event(a);
        let bytes = ty_bytes(a);
        let fail_p = ty_pair(a, fe, bytes);
        let ret_fail = ty_sum(a, r, fail_p);
        let u = ty_unit(a);
        let rest = ty_sum(a, u, ret_fail);
        let uv = mk_unit_val(a);
        let inner = mk_inl(a, u, ret_fail, uv);
        Ok(mk_inr(a, io_p, rest, inner))
    })?;

    let (ev_return_def, ev_return_unfold) = def_and_unfold(
        core,
        C_EV_RETURN,
        3,
        |a| vec![a.ty_var(2)],
        |a| {
            let q = a.ty_var(0);
            let p = a.ty_var(1);
            let r = a.ty_var(2);
            let io_p = ty_pair(a, q, p);
            let fe = ty_fail_event(a);
            let bytes = ty_bytes(a);
            let fail_p = ty_pair(a, fe, bytes);
            let ret_fail = ty_sum(a, r, fail_p);
            let u = ty_unit(a);
            let rest = ty_sum(a, u, ret_fail);
            let rv = a.mk_fvar(0, r);
            let t1 = mk_inl(a, r, fail_p, rv);
            let t2 = mk_inr(a, u, ret_fail, t1);
            let body = mk_inr(a, io_p, rest, t2);
            Ok(mk_lam(a, 0, r, body))
        },
    )?;

    let (ev_fail_closed_def, ev_fail_closed_unfold) = def_and_unfold(
        core,
        C_EV_FAIL_CLOSED,
        3,
        |a| vec![ty_fail_event(a), ty_bytes(a)],
        |a| {
            let q = a.ty_var(0);
            let p = a.ty_var(1);
            let r = a.ty_var(2);
            let io_p = ty_pair(a, q, p);
            let fe = ty_fail_event(a);
            let bytes = ty_bytes(a);
            let fail_p = ty_pair(a, fe, bytes);
            let ret_fail = ty_sum(a, r, fail_p);
            let u = ty_unit(a);
            let rest = ty_sum(a, u, ret_fail);
            let ev = a.mk_fvar(0, fe);
            let dig = a.mk_fvar(1, bytes);
            let fp = mk_pair(a, fe, bytes, ev, dig);
            let t1 = mk_inr(a, r, fail_p, fp);
            let t2 = mk_inr(a, u, ret_fail, t1);
            let body = mk_inr(a, io_p, rest, t2);
            Ok(mk_lam_many(a, &[(0, fe), (1, bytes)], body))
        },
    )?;

    // 7. Polymorphic ITree / EffectSig / Handler constructors & projections
    let (mk_itree_def, mk_itree_unfold) = def_and_unfold(
        core,
        C_MK_ITREE,
        4,
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let opt_p = ty_option(a, p);
            let sres = ty_step_res(a, s, q, r);
            vec![s, a.ty_fun(s, s), ty_fun_many(a, &[s, opt_p], sres)]
        },
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let rec_ty = a.ty_fun(s, s);
            let opt_p = ty_option(a, p);
            let sres = ty_step_res(a, s, q, r);
            let step_ty = ty_fun_many(a, &[s, opt_p], sres);
            let inner_ty = ty_pair(a, rec_ty, step_ty);
            let init_v = a.mk_fvar(0, s);
            let rec_v = a.mk_fvar(1, rec_ty);
            let step_v = a.mk_fvar(2, step_ty);
            let inner = mk_pair(a, rec_ty, step_ty, rec_v, step_v);
            let body = mk_pair(a, s, inner_ty, init_v, inner);
            Ok(mk_lam_many(a, &[(0, s), (1, rec_ty), (2, step_ty)], body))
        },
    )?;

    let (itree_init_def, itree_init_unfold) = def_and_unfold(
        core,
        C_ITREE_INIT,
        4,
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            vec![ty_itree(a, s, q, p, r)]
        },
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let rec_ty = a.ty_fun(s, s);
            let opt_p = ty_option(a, p);
            let sres = ty_step_res(a, s, q, r);
            let step_ty = ty_fun_many(a, &[s, opt_p], sres);
            let inner_ty = ty_pair(a, rec_ty, step_ty);
            let mt = ty_pair(a, s, inner_ty);
            let m = a.mk_fvar(0, mt);
            let body = mk_fst(a, s, inner_ty, m);
            Ok(mk_lam(a, 0, mt, body))
        },
    )?;

    let (itree_recover_def, itree_recover_unfold) = def_and_unfold(
        core,
        C_ITREE_RECOVER,
        4,
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            vec![ty_itree(a, s, q, p, r)]
        },
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let rec_ty = a.ty_fun(s, s);
            let opt_p = ty_option(a, p);
            let sres = ty_step_res(a, s, q, r);
            let step_ty = ty_fun_many(a, &[s, opt_p], sres);
            let inner_ty = ty_pair(a, rec_ty, step_ty);
            let mt = ty_pair(a, s, inner_ty);
            let m = a.mk_fvar(0, mt);
            let inner = mk_snd(a, s, inner_ty, m);
            let body = mk_fst(a, rec_ty, step_ty, inner);
            Ok(mk_lam(a, 0, mt, body))
        },
    )?;

    let (itree_step_def, itree_step_unfold) = def_and_unfold(
        core,
        C_ITREE_STEP,
        4,
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            vec![ty_itree(a, s, q, p, r)]
        },
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let rec_ty = a.ty_fun(s, s);
            let opt_p = ty_option(a, p);
            let sres = ty_step_res(a, s, q, r);
            let step_ty = ty_fun_many(a, &[s, opt_p], sres);
            let inner_ty = ty_pair(a, rec_ty, step_ty);
            let mt = ty_pair(a, s, inner_ty);
            let m = a.mk_fvar(0, mt);
            let inner = mk_snd(a, s, inner_ty, m);
            let body = mk_snd(a, rec_ty, step_ty, inner);
            Ok(mk_lam(a, 0, mt, body))
        },
    )?;

    // EffectSig
    let (mk_eff_sig_def, mk_eff_sig_unfold) = def_and_unfold(
        core,
        C_MK_EFF_SIG,
        2,
        |a| {
            let q = a.ty_var(0);
            let p = a.ty_var(1);
            let b = a.ty_bool();
            let b8 = ty_bv8(a);
            vec![a.ty_fun(q, b8), a.ty_fun(q, b), ty_fun_many(a, &[q, p], b)]
        },
        |a| {
            let q = a.ty_var(0);
            let p = a.ty_var(1);
            let b = a.ty_bool();
            let b8 = ty_bv8(a);
            let t_ty = a.ty_fun(q, b8);
            let vr_ty = a.ty_fun(q, b);
            let vp_ty = ty_fun_many(a, &[q, p], b);
            let inner_ty = ty_pair(a, vr_ty, vp_ty);
            let tv = a.mk_fvar(0, t_ty);
            let vrv = a.mk_fvar(1, vr_ty);
            let vpv = a.mk_fvar(2, vp_ty);
            let inner = mk_pair(a, vr_ty, vp_ty, vrv, vpv);
            let body = mk_pair(a, t_ty, inner_ty, tv, inner);
            Ok(mk_lam_many(a, &[(0, t_ty), (1, vr_ty), (2, vp_ty)], body))
        },
    )?;

    let (sig_tag_of_def, sig_tag_of_unfold) = def_and_unfold(
        core,
        C_SIG_TAG_OF,
        2,
        |a| {
            let q = a.ty_var(0);
            let p = a.ty_var(1);
            vec![ty_eff_sig(a, q, p)]
        },
        |a| {
            let q = a.ty_var(0);
            let p = a.ty_var(1);
            let b = a.ty_bool();
            let b8 = ty_bv8(a);
            let t_ty = a.ty_fun(q, b8);
            let vr_ty = a.ty_fun(q, b);
            let vp_ty = ty_fun_many(a, &[q, p], b);
            let inner_ty = ty_pair(a, vr_ty, vp_ty);
            let st = ty_pair(a, t_ty, inner_ty);
            let sig = a.mk_fvar(0, st);
            let body = mk_fst(a, t_ty, inner_ty, sig);
            Ok(mk_lam(a, 0, st, body))
        },
    )?;

    let (sig_valid_req_def, sig_valid_req_unfold) = def_and_unfold(
        core,
        C_SIG_VALID_REQ,
        2,
        |a| {
            let q = a.ty_var(0);
            let p = a.ty_var(1);
            vec![ty_eff_sig(a, q, p)]
        },
        |a| {
            let q = a.ty_var(0);
            let p = a.ty_var(1);
            let b = a.ty_bool();
            let b8 = ty_bv8(a);
            let t_ty = a.ty_fun(q, b8);
            let vr_ty = a.ty_fun(q, b);
            let vp_ty = ty_fun_many(a, &[q, p], b);
            let inner_ty = ty_pair(a, vr_ty, vp_ty);
            let st = ty_pair(a, t_ty, inner_ty);
            let sig = a.mk_fvar(0, st);
            let inner = mk_snd(a, t_ty, inner_ty, sig);
            let body = mk_fst(a, vr_ty, vp_ty, inner);
            Ok(mk_lam(a, 0, st, body))
        },
    )?;

    let (sig_valid_reply_def, sig_valid_reply_unfold) = def_and_unfold(
        core,
        C_SIG_VALID_REPLY,
        2,
        |a| {
            let q = a.ty_var(0);
            let p = a.ty_var(1);
            vec![ty_eff_sig(a, q, p)]
        },
        |a| {
            let q = a.ty_var(0);
            let p = a.ty_var(1);
            let b = a.ty_bool();
            let b8 = ty_bv8(a);
            let t_ty = a.ty_fun(q, b8);
            let vr_ty = a.ty_fun(q, b);
            let vp_ty = ty_fun_many(a, &[q, p], b);
            let inner_ty = ty_pair(a, vr_ty, vp_ty);
            let st = ty_pair(a, t_ty, inner_ty);
            let sig = a.mk_fvar(0, st);
            let inner = mk_snd(a, t_ty, inner_ty, sig);
            let body = mk_snd(a, vr_ty, vp_ty, inner);
            Ok(mk_lam(a, 0, st, body))
        },
    )?;

    // Relational Handler
    let (mk_handler_def, mk_handler_unfold) = def_and_unfold(
        core,
        C_MK_HANDLER,
        3,
        |a| {
            let w = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let b = a.ty_bool();
            vec![ty_fun_many(a, &[w, q, p, w], b), ty_fun_many(a, &[w, w], b)]
        },
        |a| {
            let w = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let b = a.ty_bool();
            let hs_ty = ty_fun_many(a, &[w, q, p, w], b);
            let hc_ty = ty_fun_many(a, &[w, w], b);
            let hs = a.mk_fvar(0, hs_ty);
            let hc = a.mk_fvar(1, hc_ty);
            let body = mk_pair(a, hs_ty, hc_ty, hs, hc);
            Ok(mk_lam_many(a, &[(0, hs_ty), (1, hc_ty)], body))
        },
    )?;

    let (handler_step_def, handler_step_unfold) = def_and_unfold(
        core,
        C_HANDLER_STEP,
        3,
        |a| {
            let w = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            vec![ty_handler(a, w, q, p)]
        },
        |a| {
            let w = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let b = a.ty_bool();
            let hs_ty = ty_fun_many(a, &[w, q, p, w], b);
            let hc_ty = ty_fun_many(a, &[w, w], b);
            let ht = ty_pair(a, hs_ty, hc_ty);
            let h = a.mk_fvar(0, ht);
            let body = mk_fst(a, hs_ty, hc_ty, h);
            Ok(mk_lam(a, 0, ht, body))
        },
    )?;

    let (handler_crash_def, handler_crash_unfold) = def_and_unfold(
        core,
        C_HANDLER_CRASH,
        3,
        |a| {
            let w = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            vec![ty_handler(a, w, q, p)]
        },
        |a| {
            let w = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let b = a.ty_bool();
            let hs_ty = ty_fun_many(a, &[w, q, p, w], b);
            let hc_ty = ty_fun_many(a, &[w, w], b);
            let ht = ty_pair(a, hs_ty, hc_ty);
            let h = a.mk_fvar(0, ht);
            let body = mk_snd(a, hs_ty, hc_ty, h);
            Ok(mk_lam(a, 0, ht, body))
        },
    )?;

    // 8. 5-clause ITreeExec (`nat_rec` over fuel; non-dropping pending_rep!)
    let (itree_exec_def, itree_exec_unfold) = def_and_unfold(
        core,
        C_ITREE_EXEC,
        5,
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let w = a.ty_var(4);
            let nat = ty_nat(a);
            let opt_p = ty_option(a, p);
            let tr_ty = ty_trace(a, q, p, r);
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let m_ty = ty_itree(a, s, q, p, r);
            vec![sig_ty, h_ty, m_ty, nat, s, opt_p, w, tr_ty, s, w]
        },
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let w = a.ty_var(4);
            let b = a.ty_bool();
            let b8 = ty_bv8(a);
            let nat = ty_nat(a);
            let opt_p = ty_option(a, p);
            let ev_ty = ty_trace_event(a, q, p, r);
            let tr_ty = ty_list(a, ev_ty);
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let m_ty = ty_itree(a, s, q, p, r);
            let fe = ty_fail_event(a);

            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let m = a.mk_fvar(2, m_ty);
            let fuel = a.mk_fvar(3, nat);
            let st = a.mk_fvar(4, s);
            let prep = a.mk_fvar(5, opt_p);
            let wv = a.mk_fvar(6, w);
            let tr = a.mk_fvar(7, tr_ty);
            let st_out = a.mk_fvar(8, s);
            let w_out = a.mk_fvar(9, w);

            let rel_ty = ty_fun_many(a, &[s, opt_p, w, tr_ty, s, w], b);

            // Clause 1 (fuel = 0): tr = [] ∧ s' = s ∧ w' = w
            let s0 = a.mk_fvar(20, s);
            let _p0 = a.mk_fvar(21, opt_p);
            let w0 = a.mk_fvar(22, w);
            let tr0 = a.mk_fvar(23, tr_ty);
            let s0_out = a.mk_fvar(24, s);
            let w0_out = a.mk_fvar(25, w);
            let nil_tr = mk_nil(a, ev_ty);
            let eq_tr0 = a.mk_eq_typed(tr_ty, tr0, nil_tr);
            let eq_s0 = a.mk_eq_typed(s, s0_out, s0);
            let eq_w0 = a.mk_eq_typed(w, w0_out, w0);
            let base_sw = mk_c_and(a, eq_s0, eq_w0);
            let base_body = mk_c_and(a, eq_tr0, base_sw);
            let base_rel = mk_lam_many(
                a,
                &[(20, s), (21, opt_p), (22, w), (23, tr_ty), (24, s), (25, w)],
                base_body,
            );

            // Step (fuel = Suc f, recursive predicate rec): Clauses 2, 3, 4, 5
            let rec = a.mk_fvar(31, rel_ty);
            let s1 = a.mk_fvar(32, s);
            let p1 = a.mk_fvar(33, opt_p);
            let w1 = a.mk_fvar(34, w);
            let tr1 = a.mk_fvar(35, tr_ty);
            let s1_out = a.mk_fvar(36, s);
            let w1_out = a.mk_fvar(37, w);

            let c_m_step = a.mk_const(C_ITREE_STEP, vec![s, q, p, r]);
            let m_step = a.mk_app(c_m_step, m);
            let c_m_rec = a.mk_const(C_ITREE_RECOVER, vec![s, q, p, r]);
            let m_recover = a.mk_app(c_m_rec, m);
            let cur_sr = mk_app2(a, m_step, s1, p1);
            let c_case_b = a.mk_const(C_STEP_RES_CASE, vec![s, q, r, b]);

            let eq_s1 = a.mk_eq_typed(s, s1_out, s1);
            let eq_w1 = a.mk_eq_typed(w, w1_out, w1);
            let eq_sw1 = mk_c_and(a, eq_s1, eq_w1);

            // Clause 2: StepRet rv => tr = [EvReturn rv] ∧ s' = s ∧ w' = w
            let rv = a.mk_fvar(40, r);
            let c_ev_ret = a.mk_const(C_EV_RETURN, vec![q, p, r]);
            let ev_ret = a.mk_app(c_ev_ret, rv);
            let ret_tr = mk_cons(a, ev_ty, ev_ret, nil_tr);
            let eq_ret_tr = a.mk_eq_typed(tr_ty, tr1, ret_tr);
            let cl_ret_body = mk_c_and(a, eq_ret_tr, eq_sw1);
            let cl_ret = mk_lam(a, 40, r, cl_ret_body);

            // Clause 4: StepReq(sn, req)
            let sn = a.mk_fvar(41, s);
            let req_v = a.mk_fvar(42, q);
            let rep_v = a.mk_fvar(43, p);
            let wn = a.mk_fvar(44, w);
            let tr_tail = a.mk_fvar(45, tr_ty);
            let fev = a.mk_fvar(46, fe);

            let c_vreq = a.mk_const(C_SIG_VALID_REQ, vec![q, p]);
            let sig_vreq = a.mk_app(c_vreq, sig);
            let c_vrep = a.mk_const(C_SIG_VALID_REPLY, vec![q, p]);
            let sig_vrep = a.mk_app(c_vrep, sig);
            let c_tag = a.mk_const(C_SIG_TAG_OF, vec![q, p]);
            let sig_tag = a.mk_app(c_tag, sig);
            let c_hstep = a.mk_const(C_HANDLER_STEP, vec![w, q, p]);
            let h_step = a.mk_app(c_hstep, h);
            let c_hcrash = a.mk_const(C_HANDLER_CRASH, vec![w, q, p]);
            let h_crash = a.mk_app(c_hcrash, h);

            let vreq_ok = a.mk_app(sig_vreq, req_v);
            let vrep_ok = mk_app2(a, sig_vrep, req_v, rep_v);
            let hstep_ok = mk_app_many(a, h_step, &[w1, req_v, rep_v, wn]);

            let c_ev_io = a.mk_const(C_EV_IO, vec![q, p, r]);
            let ev_io = mk_app2(a, c_ev_io, req_v, rep_v);
            let some_rep = mk_some(a, p, rep_v);
            let rec_io = mk_app_many(a, rec, &[sn, some_rep, wn, tr_tail, s1_out, w1_out]);
            let io_tr = mk_cons(a, ev_ty, ev_io, tr_tail);
            let eq_io_tr = a.mk_eq_typed(tr_ty, tr1, io_tr);
            let io_and = mk_c_and(a, eq_io_tr, rec_io);
            let io_ex = mk_c_exists(a, 45, tr_ty, io_and);
            let ok_branch = mk_c_and(a, vrep_ok, io_ex);

            let dom_tag = a.mk_const(C_FAIL_TRACE_DOMAIN_TAG, Vec::new());
            let c_ev_fc = a.mk_const(C_EV_FAIL_CLOSED, vec![q, p, r]);
            let ev_fc = mk_app2(a, c_ev_fc, fev, dom_tag);
            let c_fev_tag = a.mk_const(C_FAIL_REQ_TAG, Vec::new());
            let fev_tag = a.mk_app(c_fev_tag, fev);
            let req_tag = a.mk_app(sig_tag, req_v);
            let fc_tr = mk_cons(a, ev_ty, ev_fc, nil_tr);
            let eq_fc_tr = a.mk_eq_typed(tr_ty, tr1, fc_tr);
            let eq_fc_tag = a.mk_eq_typed(b8, fev_tag, req_tag);
            let fc_inner = mk_c_and(a, eq_fc_tag, eq_sw1);
            let fc_all = mk_c_and(a, eq_fc_tr, fc_inner);
            let fc_ex = mk_c_exists(a, 46, fe, fc_all);
            let not_vrep = mk_c_not(a, vrep_ok);
            let fc_branch = mk_c_and(a, not_vrep, fc_ex);

            let ok_or_fc = mk_c_or(a, ok_branch, fc_branch);
            let h_and_res = mk_c_and(a, hstep_ok, ok_or_fc);
            let ex_wn = mk_c_exists(a, 44, w, h_and_res);
            let ex_rep = mk_c_exists(a, 43, p, ex_wn);
            let cl_req_body = mk_c_and(a, vreq_ok, ex_rep);
            let cl_req = mk_lam_many(a, &[(41, s), (42, q)], cl_req_body);

            // Clause 3: StepTau sn => rec sn None w tr s' w'
            let none_p = mk_none(a, p);
            let tau_rec = mk_app_many(a, rec, &[sn, none_p, w1, tr1, s1_out, w1_out]);
            let cl_tau = mk_lam(a, 41, s, tau_rec);

            // StepFault fev => tr = [EvFailClosed fev FAIL_TRACE_DOMAIN_TAG] ∧ s' = s ∧ w' = w
            let fev2 = a.mk_fvar(47, fe);
            let ev_fc2 = mk_app2(a, c_ev_fc, fev2, dom_tag);
            let fc2_tr = mk_cons(a, ev_ty, ev_fc2, nil_tr);
            let eq_fc2_tr = a.mk_eq_typed(tr_ty, tr1, fc2_tr);
            let cl_fault_body = mk_c_and(a, eq_fc2_tr, eq_sw1);
            let cl_fault = mk_lam(a, 47, fe, cl_fault_body);

            let step_dispatch =
                mk_app_many(a, c_case_b, &[cur_sr, cl_ret, cl_req, cl_tau, cl_fault]);

            // Clause 5 (Spontaneous Crash at pending_rep = None)
            let wc = a.mk_fvar(48, w);
            let tr_c = a.mk_fvar(49, tr_ty);
            let ev_cr = a.mk_const(C_EV_CRASH, vec![q, p, r]);
            let rec_s1 = a.mk_app(m_recover, s1);
            let crash_rec = mk_app_many(a, rec, &[rec_s1, none_p, wc, tr_c, s1_out, w1_out]);
            let hcrash_ok = mk_app2(a, h_crash, w1, wc);
            let cr_tr = mk_cons(a, ev_ty, ev_cr, tr_c);
            let eq_cr_tr = a.mk_eq_typed(tr_ty, tr1, cr_tr);
            let cr_inner = mk_c_and(a, eq_cr_tr, crash_rec);
            let cr_all = mk_c_and(a, hcrash_ok, cr_inner);
            let ex_trc = mk_c_exists(a, 49, tr_ty, cr_all);
            let ex_wc = mk_c_exists(a, 48, w, ex_trc);
            let eq_p1_none = a.mk_eq_typed(opt_p, p1, none_p);
            let cl_crash = mk_c_and(a, eq_p1_none, ex_wc);

            let step_or_crash = mk_c_or(a, step_dispatch, cl_crash);
            let step_rel = mk_lam_many(
                a,
                &[
                    (30, nat),
                    (31, rel_ty),
                    (32, s),
                    (33, opt_p),
                    (34, w),
                    (35, tr_ty),
                    (36, s),
                    (37, w),
                ],
                step_or_crash,
            );

            let rec_fn = mk_nat_rec(a, rel_ty, base_rel, step_rel, fuel);
            let body = mk_app_many(a, rec_fn, &[st, prep, wv, tr, st_out, w_out]);
            Ok(mk_lam_many(
                a,
                &[
                    (0, sig_ty),
                    (1, h_ty),
                    (2, m_ty),
                    (3, nat),
                    (4, s),
                    (5, opt_p),
                    (6, w),
                    (7, tr_ty),
                    (8, s),
                    (9, w),
                ],
                body,
            ))
        },
    )?;

    // 9. Semantic predicates
    let (itree_trace_of_def, itree_trace_of_unfold) = def_and_unfold(
        core,
        C_ITREE_TRACE_OF,
        5,
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let w = a.ty_var(4);
            vec![
                ty_eff_sig(a, q, p),
                ty_handler(a, w, q, p),
                ty_itree(a, s, q, p, r),
                w,
                ty_trace(a, q, p, r),
            ]
        },
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let w = a.ty_var(4);
            let nat = ty_nat(a);
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let m_ty = ty_itree(a, s, q, p, r);
            let tr_ty = ty_trace(a, q, p, r);

            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let m = a.mk_fvar(2, m_ty);
            let wv = a.mk_fvar(3, w);
            let tr = a.mk_fvar(4, tr_ty);

            let fuel = a.mk_fvar(10, nat);
            let s_out = a.mk_fvar(11, s);
            let w_out = a.mk_fvar(12, w);
            let c_init = a.mk_const(C_ITREE_INIT, vec![s, q, p, r]);
            let init_s = a.mk_app(c_init, m);
            let none_p = mk_none(a, p);
            let c_exec = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w]);
            let exec = mk_app_many(
                a,
                c_exec,
                &[sig, h, m, fuel, init_s, none_p, wv, tr, s_out, w_out],
            );
            let e1 = mk_c_exists(a, 12, w, exec);
            let e2 = mk_c_exists(a, 11, s, e1);
            let body = mk_c_exists(a, 10, nat, e2);
            Ok(mk_lam_many(
                a,
                &[(0, sig_ty), (1, h_ty), (2, m_ty), (3, w), (4, tr_ty)],
                body,
            ))
        },
    )?;

    let (itree_trace_equiv_def, itree_trace_equiv_unfold) = def_and_unfold(
        core,
        C_ITREE_TRACE_EQUIV,
        6,
        |a| {
            let s1 = a.ty_var(0);
            let s2 = a.ty_var(1);
            let q = a.ty_var(2);
            let p = a.ty_var(3);
            let r = a.ty_var(4);
            let w = a.ty_var(5);
            vec![
                ty_eff_sig(a, q, p),
                ty_handler(a, w, q, p),
                ty_itree(a, s1, q, p, r),
                ty_itree(a, s2, q, p, r),
                w,
            ]
        },
        |a| {
            let s1 = a.ty_var(0);
            let s2 = a.ty_var(1);
            let q = a.ty_var(2);
            let p = a.ty_var(3);
            let r = a.ty_var(4);
            let w = a.ty_var(5);
            let b = a.ty_bool();
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let m1_ty = ty_itree(a, s1, q, p, r);
            let m2_ty = ty_itree(a, s2, q, p, r);
            let tr_ty = ty_trace(a, q, p, r);

            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let m1 = a.mk_fvar(2, m1_ty);
            let m2 = a.mk_fvar(3, m2_ty);
            let wv = a.mk_fvar(4, w);
            let tr = a.mk_fvar(10, tr_ty);
            let c1 = a.mk_const(C_ITREE_TRACE_OF, vec![s1, q, p, r, w]);
            let t1 = mk_app_many(a, c1, &[sig, h, m1, wv, tr]);
            let c2 = a.mk_const(C_ITREE_TRACE_OF, vec![s2, q, p, r, w]);
            let t2 = mk_app_many(a, c2, &[sig, h, m2, wv, tr]);
            let eq = a.mk_eq_typed(b, t1, t2);
            let body = mk_c_forall(a, 10, tr_ty, eq);
            Ok(mk_lam_many(
                a,
                &[(0, sig_ty), (1, h_ty), (2, m1_ty), (3, m2_ty), (4, w)],
                body,
            ))
        },
    )?;

    let (itree_refines_def, itree_refines_unfold) = def_and_unfold(
        core,
        C_ITREE_REFINES,
        6,
        |a| {
            let s1 = a.ty_var(0);
            let s2 = a.ty_var(1);
            let q = a.ty_var(2);
            let p = a.ty_var(3);
            let r = a.ty_var(4);
            let w = a.ty_var(5);
            vec![
                ty_eff_sig(a, q, p),
                ty_handler(a, w, q, p),
                ty_itree(a, s1, q, p, r),
                ty_itree(a, s2, q, p, r),
                w,
            ]
        },
        |a| {
            let s1 = a.ty_var(0);
            let s2 = a.ty_var(1);
            let q = a.ty_var(2);
            let p = a.ty_var(3);
            let r = a.ty_var(4);
            let w = a.ty_var(5);
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let m1_ty = ty_itree(a, s1, q, p, r);
            let m2_ty = ty_itree(a, s2, q, p, r);
            let tr_ty = ty_trace(a, q, p, r);

            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let m_impl = a.mk_fvar(2, m1_ty);
            let m_spec = a.mk_fvar(3, m2_ty);
            let wv = a.mk_fvar(4, w);
            let tr = a.mk_fvar(10, tr_ty);
            let c1 = a.mk_const(C_ITREE_TRACE_OF, vec![s1, q, p, r, w]);
            let t_impl = mk_app_many(a, c1, &[sig, h, m_impl, wv, tr]);
            let c2 = a.mk_const(C_ITREE_TRACE_OF, vec![s2, q, p, r, w]);
            let t_spec = mk_app_many(a, c2, &[sig, h, m_spec, wv, tr]);
            let imp = mk_c_imp(a, t_impl, t_spec);
            let body = mk_c_forall(a, 10, tr_ty, imp);
            Ok(mk_lam_many(
                a,
                &[(0, sig_ty), (1, h_ty), (2, m1_ty), (3, m2_ty), (4, w)],
                body,
            ))
        },
    )?;

    let (itree_quot_refines_def, itree_quot_refines_unfold) = def_and_unfold(
        core,
        C_ITREE_QUOT_REFINES,
        6,
        |a| {
            let s1 = a.ty_var(0);
            let s2 = a.ty_var(1);
            let q = a.ty_var(2);
            let p = a.ty_var(3);
            let r = a.ty_var(4);
            let w = a.ty_var(5);
            let b = a.ty_bool();
            let tr_ty = ty_trace(a, q, p, r);
            vec![
                ty_eff_sig(a, q, p),
                ty_handler(a, w, q, p),
                ty_fun_many(a, &[tr_ty, tr_ty], b),
                ty_itree(a, s1, q, p, r),
                ty_itree(a, s2, q, p, r),
                w,
            ]
        },
        |a| {
            let s1 = a.ty_var(0);
            let s2 = a.ty_var(1);
            let q = a.ty_var(2);
            let p = a.ty_var(3);
            let r = a.ty_var(4);
            let w = a.ty_var(5);
            let b = a.ty_bool();
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let m1_ty = ty_itree(a, s1, q, p, r);
            let m2_ty = ty_itree(a, s2, q, p, r);
            let tr_ty = ty_trace(a, q, p, r);
            let qrel_ty = ty_fun_many(a, &[tr_ty, tr_ty], b);

            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let qrel = a.mk_fvar(2, qrel_ty);
            let m_impl = a.mk_fvar(3, m1_ty);
            let m_spec = a.mk_fvar(4, m2_ty);
            let wv = a.mk_fvar(5, w);
            let tr = a.mk_fvar(10, tr_ty);
            let tr_s = a.mk_fvar(11, tr_ty);
            let c1 = a.mk_const(C_ITREE_TRACE_OF, vec![s1, q, p, r, w]);
            let t_impl = mk_app_many(a, c1, &[sig, h, m_impl, wv, tr]);
            let c2 = a.mk_const(C_ITREE_TRACE_OF, vec![s2, q, p, r, w]);
            let t_spec = mk_app_many(a, c2, &[sig, h, m_spec, wv, tr_s]);
            let qapp = mk_app2(a, qrel, tr_s, tr);
            let conj = mk_c_and(a, t_spec, qapp);
            let ex = mk_c_exists(a, 11, tr_ty, conj);
            let imp = mk_c_imp(a, t_impl, ex);
            let body = mk_c_forall(a, 10, tr_ty, imp);
            Ok(mk_lam_many(
                a,
                &[
                    (0, sig_ty),
                    (1, h_ty),
                    (2, qrel_ty),
                    (3, m1_ty),
                    (4, m2_ty),
                    (5, w),
                ],
                body,
            ))
        },
    )?;

    let (itree_safe_def, itree_safe_unfold) = def_and_unfold(
        core,
        C_ITREE_SAFE,
        5,
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let w = a.ty_var(4);
            let b = a.ty_bool();
            let tr_ty = ty_trace(a, q, p, r);
            vec![
                ty_eff_sig(a, q, p),
                ty_handler(a, w, q, p),
                ty_itree(a, s, q, p, r),
                w,
                a.ty_fun(tr_ty, b),
            ]
        },
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let w = a.ty_var(4);
            let b = a.ty_bool();
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let m_ty = ty_itree(a, s, q, p, r);
            let tr_ty = ty_trace(a, q, p, r);
            let pred_ty = a.ty_fun(tr_ty, b);

            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let m = a.mk_fvar(2, m_ty);
            let wv = a.mk_fvar(3, w);
            let pred = a.mk_fvar(4, pred_ty);
            let tr = a.mk_fvar(10, tr_ty);
            let c_tof = a.mk_const(C_ITREE_TRACE_OF, vec![s, q, p, r, w]);
            let tof = mk_app_many(a, c_tof, &[sig, h, m, wv, tr]);
            let p_tr = a.mk_app(pred, tr);
            let imp = mk_c_imp(a, tof, p_tr);
            let body = mk_c_forall(a, 10, tr_ty, imp);
            Ok(mk_lam_many(
                a,
                &[(0, sig_ty), (1, h_ty), (2, m_ty), (3, w), (4, pred_ty)],
                body,
            ))
        },
    )?;

    let (handler_simulates_def, handler_simulates_unfold) = def_and_unfold(
        core,
        C_HANDLER_SIMULATES,
        4,
        |a| {
            let w_os = a.ty_var(0);
            let w_abs = a.ty_var(1);
            let q = a.ty_var(2);
            let p = a.ty_var(3);
            let b = a.ty_bool();
            vec![
                ty_fun_many(a, &[w_os, w_abs], b),
                ty_handler(a, w_os, q, p),
                ty_handler(a, w_abs, q, p),
            ]
        },
        |a| {
            let w_os = a.ty_var(0);
            let w_abs = a.ty_var(1);
            let q = a.ty_var(2);
            let p = a.ty_var(3);
            let b = a.ty_bool();
            let rw_ty = ty_fun_many(a, &[w_os, w_abs], b);
            let h_os_ty = ty_handler(a, w_os, q, p);
            let h_abs_ty = ty_handler(a, w_abs, q, p);

            let rw = a.mk_fvar(0, rw_ty);
            let h_os = a.mk_fvar(1, h_os_ty);
            let h_abs = a.mk_fvar(2, h_abs_ty);

            let wo = a.mk_fvar(10, w_os);
            let wa = a.mk_fvar(11, w_abs);
            let req = a.mk_fvar(12, q);
            let rep = a.mk_fvar(13, p);
            let wo2 = a.mk_fvar(14, w_os);
            let wa2 = a.mk_fvar(15, w_abs);

            let c_os_step = a.mk_const(C_HANDLER_STEP, vec![w_os, q, p]);
            let os_step = a.mk_app(c_os_step, h_os);
            let c_abs_step = a.mk_const(C_HANDLER_STEP, vec![w_abs, q, p]);
            let abs_step = a.mk_app(c_abs_step, h_abs);
            let c_os_crash = a.mk_const(C_HANDLER_CRASH, vec![w_os, q, p]);
            let os_crash = a.mk_app(c_os_crash, h_os);
            let c_abs_crash = a.mk_const(C_HANDLER_CRASH, vec![w_abs, q, p]);
            let abs_crash = a.mk_app(c_abs_crash, h_abs);

            let os_s = mk_app_many(a, os_step, &[wo, req, rep, wo2]);
            let abs_s = mk_app_many(a, abs_step, &[wa, req, rep, wa2]);
            let rw2 = mk_app2(a, rw, wo2, wa2);
            let s_conj = mk_c_and(a, abs_s, rw2);
            let s_ex = mk_c_exists(a, 15, w_abs, s_conj);
            let s_imp = mk_c_imp(a, os_s, s_ex);
            let s_f1 = mk_c_forall(a, 14, w_os, s_imp);
            let s_f2 = mk_c_forall(a, 13, p, s_f1);
            let step_clause = mk_c_forall(a, 12, q, s_f2);

            let os_c = mk_app2(a, os_crash, wo, wo2);
            let abs_c = mk_app2(a, abs_crash, wa, wa2);
            let c_conj = mk_c_and(a, abs_c, rw2);
            let c_ex = mk_c_exists(a, 15, w_abs, c_conj);
            let c_imp = mk_c_imp(a, os_c, c_ex);
            let crash_clause = mk_c_forall(a, 14, w_os, c_imp);

            let both = mk_c_and(a, step_clause, crash_clause);
            let rw_hyp = mk_app2(a, rw, wo, wa);
            let imp = mk_c_imp(a, rw_hyp, both);
            let f_wa = mk_c_forall(a, 11, w_abs, imp);
            let body = mk_c_forall(a, 10, w_os, f_wa);
            Ok(mk_lam_many(a, &[(0, rw_ty), (1, h_os_ty), (2, h_abs_ty)], body))
        },
    )?;

    let (itree_fwd_sim_def, itree_fwd_sim_unfold) = def_and_unfold(
        core,
        C_ITREE_FWD_SIM,
        5,
        |a| {
            let s1 = a.ty_var(0);
            let s2 = a.ty_var(1);
            let q = a.ty_var(2);
            let p = a.ty_var(3);
            let r = a.ty_var(4);
            let b = a.ty_bool();
            vec![
                ty_fun_many(a, &[s1, s2], b),
                ty_itree(a, s1, q, p, r),
                ty_itree(a, s2, q, p, r),
            ]
        },
        |a| {
            let s1 = a.ty_var(0);
            let s2 = a.ty_var(1);
            let q = a.ty_var(2);
            let p = a.ty_var(3);
            let r = a.ty_var(4);
            let b = a.ty_bool();
            let rs_ty = ty_fun_many(a, &[s1, s2], b);
            let m1_ty = ty_itree(a, s1, q, p, r);
            let m2_ty = ty_itree(a, s2, q, p, r);
            let opt_p = ty_option(a, p);
            let sr2_ty = ty_step_res(a, s2, q, r);
            let fe = ty_fail_event(a);

            let rs = a.mk_fvar(0, rs_ty);
            let m1 = a.mk_fvar(1, m1_ty);
            let m2 = a.mk_fvar(2, m2_ty);

            let c_init1 = a.mk_const(C_ITREE_INIT, vec![s1, q, p, r]);
            let init1 = a.mk_app(c_init1, m1);
            let c_init2 = a.mk_const(C_ITREE_INIT, vec![s2, q, p, r]);
            let init2 = a.mk_app(c_init2, m2);
            let c_rec1 = a.mk_const(C_ITREE_RECOVER, vec![s1, q, p, r]);
            let rec1 = a.mk_app(c_rec1, m1);
            let c_rec2 = a.mk_const(C_ITREE_RECOVER, vec![s2, q, p, r]);
            let rec2 = a.mk_app(c_rec2, m2);
            let c_step1 = a.mk_const(C_ITREE_STEP, vec![s1, q, p, r]);
            let step1 = a.mk_app(c_step1, m1);
            let c_step2 = a.mk_const(C_ITREE_STEP, vec![s2, q, p, r]);
            let step2 = a.mk_app(c_step2, m2);

            let init_ok = mk_app2(a, rs, init1, init2);

            let x1 = a.mk_fvar(10, s1);
            let x2 = a.mk_fvar(11, s2);
            let prep = a.mk_fvar(12, opt_p);

            let sr1 = mk_app2(a, step1, x1, prep);
            let sr2 = mk_app2(a, step2, x2, prep);

            let c_case1 = a.mk_const(C_STEP_RES_CASE, vec![s1, q, r, b]);
            let rv = a.mk_fvar(20, r);
            let c_ret2 = a.mk_const(C_STEP_RET, vec![s2, q, r]);
            let ret2_rv = a.mk_app(c_ret2, rv);
            let eq_ret2 = a.mk_eq_typed(sr2_ty, sr2, ret2_rv);
            let on_ret = mk_lam(a, 20, r, eq_ret2);

            let x1n = a.mk_fvar(21, s1);
            let req = a.mk_fvar(22, q);
            let x2n = a.mk_fvar(23, s2);
            let c_req2 = a.mk_const(C_STEP_REQ, vec![s2, q, r]);
            let req2_app = mk_app2(a, c_req2, x2n, req);
            let eq_req2 = a.mk_eq_typed(sr2_ty, sr2, req2_app);
            let rs_n = mk_app2(a, rs, x1n, x2n);
            let req_conj = mk_c_and(a, eq_req2, rs_n);
            let req_ex = mk_c_exists(a, 23, s2, req_conj);
            let on_req = mk_lam_many(a, &[(21, s1), (22, q)], req_ex);

            let c_tau2 = a.mk_const(C_STEP_TAU, vec![s2, q, r]);
            let tau2_app = a.mk_app(c_tau2, x2n);
            let eq_tau2 = a.mk_eq_typed(sr2_ty, sr2, tau2_app);
            let tau_conj = mk_c_and(a, eq_tau2, rs_n);
            let tau_ex = mk_c_exists(a, 23, s2, tau_conj);
            let on_tau = mk_lam(a, 21, s1, tau_ex);

            let fev = a.mk_fvar(24, fe);
            let c_fault2 = a.mk_const(C_STEP_FAULT, vec![s2, q, r]);
            let fault2_app = a.mk_app(c_fault2, fev);
            let eq_fault2 = a.mk_eq_typed(sr2_ty, sr2, fault2_app);
            let on_fault = mk_lam(a, 24, fe, eq_fault2);

            let step_match = mk_app_many(a, c_case1, &[sr1, on_ret, on_req, on_tau, on_fault]);
            let step_all = mk_c_forall(a, 12, opt_p, step_match);
            let rx1 = a.mk_app(rec1, x1);
            let rx2 = a.mk_app(rec2, x2);
            let rec_ok = mk_app2(a, rs, rx1, rx2);
            let both = mk_c_and(a, rec_ok, step_all);
            let rs_x = mk_app2(a, rs, x1, x2);
            let imp = mk_c_imp(a, rs_x, both);
            let f_x2 = mk_c_forall(a, 11, s2, imp);
            let body_all = mk_c_forall(a, 10, s1, f_x2);
            let body = mk_c_and(a, init_ok, body_all);
            Ok(mk_lam_many(a, &[(0, rs_ty), (1, m1_ty), (2, m2_ty)], body))
        },
    )?;

    let (closed_effects_def, closed_effects_unfold) = def_and_unfold(
        core,
        C_CLOSED_EFFECTS,
        4,
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let b = a.ty_bool();
            vec![a.ty_fun(q, b), ty_itree(a, s, q, p, r)]
        },
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let b = a.ty_bool();
            let allow_ty = a.ty_fun(q, b);
            let m_ty = ty_itree(a, s, q, p, r);
            let opt_p = ty_option(a, p);
            let sr_ty = ty_step_res(a, s, q, r);

            let allow = a.mk_fvar(0, allow_ty);
            let m = a.mk_fvar(1, m_ty);
            let st = a.mk_fvar(10, s);
            let prep = a.mk_fvar(11, opt_p);
            let sn = a.mk_fvar(12, s);
            let req = a.mk_fvar(13, q);
            let c_step = a.mk_const(C_ITREE_STEP, vec![s, q, p, r]);
            let m_step = a.mk_app(c_step, m);
            let lhs = mk_app2(a, m_step, st, prep);
            let c_sreq = a.mk_const(C_STEP_REQ, vec![s, q, r]);
            let rhs = mk_app2(a, c_sreq, sn, req);
            let eq = a.mk_eq_typed(sr_ty, lhs, rhs);
            let al = a.mk_app(allow, req);
            let inner = mk_c_imp(a, eq, al);
            let f1 = mk_c_forall(a, 13, q, inner);
            let f2 = mk_c_forall(a, 12, s, f1);
            let f3 = mk_c_forall(a, 11, opt_p, f2);
            let body = mk_c_forall(a, 10, s, f3);
            Ok(mk_lam_many(a, &[(0, allow_ty), (1, m_ty)], body))
        },
    )?;

    let (mine_allow_pred_def, mine_allow_pred_unfold) = def_and_unfold(
        core,
        C_MINE_ALLOW_PRED,
        0,
        |a| vec![ty_eff_req(a)],
        |a| {
            let b8 = ty_bv8(a);
            let b64 = ty_bv64(a);
            let req_ty = ty_eff_req(a);
            let req = a.mk_fvar(0, req_ty);
            let c_tag = a.mk_const(C_EFF_REQ_TAG, Vec::new());
            let tag = a.mk_app(c_tag, req);
            let c_arg0 = a.mk_const(C_EFF_REQ_ARG0, Vec::new());
            let arg0 = a.mk_app(c_arg0, req);
            let t_write = a.mk_const(C_TAG_FS_WRITE, Vec::new());
            let eq_write = a.mk_eq_typed(b8, tag, t_write);
            let no_write = mk_c_not(a, eq_write);
            let t_spawn = a.mk_const(C_TAG_PROC_SPAWN_TCB, Vec::new());
            let eq_spawn = a.mk_eq_typed(b8, tag, t_spawn);
            let k_launcher = a.mk_const(C_PROC_SPAWN_LAUNCHER, Vec::new());
            let eq_launcher = a.mk_eq_typed(b64, arg0, k_launcher);
            let is_launcher_spawn = mk_c_and(a, eq_spawn, eq_launcher);
            let no_launcher = mk_c_not(a, is_launcher_spawn);
            let body = mk_c_and(a, no_write, no_launcher);
            Ok(mk_lam(a, 0, req_ty, body))
        },
    )?;

    let (fail_closed_external_def, fail_closed_external_unfold) = def_and_unfold(
        core,
        C_FAIL_CLOSED_EXTERNAL,
        5,
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let w = a.ty_var(4);
            vec![
                ty_eff_sig(a, q, p),
                ty_handler(a, w, q, p),
                ty_itree(a, s, q, p, r),
            ]
        },
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let w = a.ty_var(4);
            let b8 = ty_bv8(a);
            let nat = ty_nat(a);
            let opt_p = ty_option(a, p);
            let ev_ty = ty_trace_event(a, q, p, r);
            let tr_ty = ty_list(a, ev_ty);
            let sr_ty = ty_step_res(a, s, q, r);
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let m_ty = ty_itree(a, s, q, p, r);
            let fe = ty_fail_event(a);

            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let m = a.mk_fvar(2, m_ty);

            let fuel = a.mk_fvar(10, nat);
            let st = a.mk_fvar(11, s);
            let prep = a.mk_fvar(12, opt_p);
            let wv = a.mk_fvar(13, w);
            let tr = a.mk_fvar(14, tr_ty);
            let s_out = a.mk_fvar(15, s);
            let w_out = a.mk_fvar(16, w);
            let sn = a.mk_fvar(17, s);
            let req = a.mk_fvar(18, q);

            let sfuel = mk_nat_suc(a, fuel);
            let c_exec = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w]);
            let exec = mk_app_many(a, c_exec, &[sig, h, m, sfuel, st, prep, wv, tr, s_out, w_out]);
            let c_mstep = a.mk_const(C_ITREE_STEP, vec![s, q, p, r]);
            let m_step = a.mk_app(c_mstep, m);
            let st_sr = mk_app2(a, m_step, st, prep);
            let c_sreq = a.mk_const(C_STEP_REQ, vec![s, q, r]);
            let req_sr = mk_app2(a, c_sreq, sn, req);
            let step_eq = a.mk_eq_typed(sr_ty, st_sr, req_sr);

            let c_vrep = a.mk_const(C_SIG_VALID_REPLY, vec![q, p]);
            let sig_vrep = a.mk_app(c_vrep, sig);
            let c_tag = a.mk_const(C_SIG_TAG_OF, vec![q, p]);
            let sig_tag = a.mk_app(c_tag, sig);
            let c_hcrash = a.mk_const(C_HANDLER_CRASH, vec![w, q, p]);
            let h_crash = a.mk_app(c_hcrash, h);

            let rep_v = a.mk_fvar(19, p);
            let vrep_app = mk_app2(a, sig_vrep, req, rep_v);
            let not_vrep = mk_c_not(a, vrep_app);
            let all_bad_rep = mk_c_forall(a, 19, p, not_vrep);

            let wc = a.mk_fvar(20, w);
            let none_p = mk_none(a, p);
            let eq_p_none = a.mk_eq_typed(opt_p, prep, none_p);
            let hc_app = mk_app2(a, h_crash, wv, wc);
            let ex_wc = mk_c_exists(a, 20, w, hc_app);
            let can_crash = mk_c_and(a, eq_p_none, ex_wc);
            let no_crash = mk_c_not(a, can_crash);

            let fev = a.mk_fvar(21, fe);
            let dom_tag = a.mk_const(C_FAIL_TRACE_DOMAIN_TAG, Vec::new());
            let c_ev_fc = a.mk_const(C_EV_FAIL_CLOSED, vec![q, p, r]);
            let ev_fc = mk_app2(a, c_ev_fc, fev, dom_tag);
            let nil_tr = mk_nil(a, ev_ty);
            let fc_tr = mk_cons(a, ev_ty, ev_fc, nil_tr);
            let eq_tr = a.mk_eq_typed(tr_ty, tr, fc_tr);
            let c_fev_tag = a.mk_const(C_FAIL_REQ_TAG, Vec::new());
            let fev_tag = a.mk_app(c_fev_tag, fev);
            let req_tag = a.mk_app(sig_tag, req);
            let eq_tag = a.mk_eq_typed(b8, fev_tag, req_tag);
            let fc_conj = mk_c_and(a, eq_tr, eq_tag);
            let fc_ex = mk_c_exists(a, 21, fe, fc_conj);
            let eq_sout = a.mk_eq_typed(s, s_out, st);
            let eq_wout = a.mk_eq_typed(w, w_out, wv);
            let eq_sw = mk_c_and(a, eq_sout, eq_wout);
            let concl = mk_c_and(a, fc_ex, eq_sw);

            let h1 = mk_c_and(a, all_bad_rep, no_crash);
            let h2 = mk_c_and(a, step_eq, h1);
            let hyps = mk_c_and(a, exec, h2);
            let mut body = mk_c_imp(a, hyps, concl);
            for &(vid, vty) in [
                (18, q),
                (17, s),
                (16, w),
                (15, s),
                (14, tr_ty),
                (13, w),
                (12, opt_p),
                (11, s),
                (10, nat),
            ]
            .iter()
            {
                body = mk_c_forall(a, vid, vty, body);
            }
            Ok(mk_lam_many(a, &[(0, sig_ty), (1, h_ty), (2, m_ty)], body))
        },
    )?;

    // 10. ITree combinators: itree_ret, itree_bind, itree_handle, itree_run_n
    let (itree_ret_def, itree_ret_unfold) = def_and_unfold(
        core,
        C_ITREE_RET,
        3,
        |a| vec![a.ty_var(2)],
        |a| {
            let q = a.ty_var(0);
            let p = a.ty_var(1);
            let r = a.ty_var(2);
            let u = ty_unit(a);
            let opt_p = ty_option(a, p);
            let rv = a.mk_fvar(0, r);
            let uv = mk_unit_val(a);
            let u10 = a.mk_fvar(10, u);
            let rec_fn = mk_lam(a, 10, u, u10);
            let c_sret = a.mk_const(C_STEP_RET, vec![u, q, r]);
            let sret_rv = a.mk_app(c_sret, rv);
            let step_fn = mk_lam_many(a, &[(10, u), (11, opt_p)], sret_rv);
            let c_mk = a.mk_const(C_MK_ITREE, vec![u, q, p, r]);
            let body = mk_app3(a, c_mk, uv, rec_fn, step_fn);
            Ok(mk_lam(a, 0, r, body))
        },
    )?;

    let (itree_bind_def, itree_bind_unfold) = def_and_unfold(
        core,
        C_ITREE_BIND,
        6,
        |a| {
            let s1 = a.ty_var(0);
            let s2 = a.ty_var(1);
            let q = a.ty_var(2);
            let p = a.ty_var(3);
            let ta = a.ty_var(4);
            let tb = a.ty_var(5);
            let m1_ty = ty_itree(a, s1, q, p, ta);
            let m2_ty = ty_itree(a, s2, q, p, tb);
            vec![m1_ty, a.ty_fun(ta, m2_ty)]
        },
        |a| {
            let s1 = a.ty_var(0);
            let s2 = a.ty_var(1);
            let q = a.ty_var(2);
            let p = a.ty_var(3);
            let ta = a.ty_var(4);
            let tb = a.ty_var(5);
            let opt_p = ty_option(a, p);
            let m1_ty = ty_itree(a, s1, q, p, ta);
            let m2_ty = ty_itree(a, s2, q, p, tb);
            let k_ty = a.ty_fun(ta, m2_ty);
            let a_s2 = ty_pair(a, ta, s2);
            let st = ty_sum(a, s1, a_s2);
            let sres_b = ty_step_res(a, st, q, tb);

            let m = a.mk_fvar(0, m1_ty);
            let k = a.mk_fvar(1, k_ty);

            let c_m_init = a.mk_const(C_ITREE_INIT, vec![s1, q, p, ta]);
            let m_init = a.mk_app(c_m_init, m);
            let c_m_rec = a.mk_const(C_ITREE_RECOVER, vec![s1, q, p, ta]);
            let m_rec = a.mk_app(c_m_rec, m);
            let c_m_step = a.mk_const(C_ITREE_STEP, vec![s1, q, p, ta]);
            let m_step = a.mk_app(c_m_step, m);

            let init_st = mk_inl(a, s1, a_s2, m_init);

            // recover
            let x1 = a.mk_fvar(10, s1);
            let pr = a.mk_fvar(11, a_s2);
            let pr_a = mk_fst(a, ta, s2, pr);
            let pr_s2 = mk_snd(a, ta, s2, pr);
            let k_pra = a.mk_app(k, pr_a);
            let c_k_rec = a.mk_const(C_ITREE_RECOVER, vec![s2, q, p, tb]);
            let ka_rec = a.mk_app(c_k_rec, k_pra);
            let rx1 = a.mk_app(m_rec, x1);
            let inl_rx1 = mk_inl(a, s1, a_s2, rx1);
            let rec_inl = mk_lam(a, 10, s1, inl_rx1);
            let r_s2 = a.mk_app(ka_rec, pr_s2);
            let pr_rec = mk_pair(a, ta, s2, pr_a, r_s2);
            let inr_rec = mk_inr(a, s1, a_s2, pr_rec);
            let rec_inr = mk_lam(a, 11, a_s2, inr_rec);
            let sv = a.mk_fvar(12, st);
            let sc_rec = mk_sum_case(a, s1, a_s2, st, sv, rec_inl, rec_inr);
            let rec_fn = mk_lam(a, 12, st, sc_rec);

            // step
            let prep = a.mk_fvar(13, opt_p);
            let av = a.mk_fvar(14, ta);
            let x2v = a.mk_fvar(15, s2);
            let pr_ax2 = mk_pair(a, ta, s2, av, x2v);
            let inr_ax2 = mk_inr(a, s1, a_s2, pr_ax2);
            let lift_inr_a = mk_lam(a, 15, s2, inr_ax2);
            let ka = a.mk_app(k, av);
            let c_k_init = a.mk_const(C_ITREE_INIT, vec![s2, q, p, tb]);
            let ka_init = a.mk_app(c_k_init, ka);
            let c_k_step = a.mk_const(C_ITREE_STEP, vec![s2, q, p, tb]);
            let ka_step = a.mk_app(c_k_step, ka);
            let ka_first = mk_app2(a, ka_step, ka_init, prep);
            let c_map = a.mk_const(C_STEP_RES_MAP_STATE, vec![s2, q, tb, st]);
            let map_ka = mk_app2(a, c_map, lift_inr_a, ka_first);
            let on_m_ret = mk_lam(a, 14, ta, map_ka);

            let x1n = a.mk_fvar(16, s1);
            let qv = a.mk_fvar(17, q);
            let inl_x1n = mk_inl(a, s1, a_s2, x1n);
            let c_sreq_b = a.mk_const(C_STEP_REQ, vec![st, q, tb]);
            let req_b = mk_app2(a, c_sreq_b, inl_x1n, qv);
            let on_m_req = mk_lam_many(a, &[(16, s1), (17, q)], req_b);
            let c_stau_b = a.mk_const(C_STEP_TAU, vec![st, q, tb]);
            let tau_b = a.mk_app(c_stau_b, inl_x1n);
            let on_m_tau = mk_lam(a, 16, s1, tau_b);
            let on_m_fault = a.mk_const(C_STEP_FAULT, vec![st, q, tb]);
            let m_sr = mk_app2(a, m_step, x1, prep);
            let c_scase = a.mk_const(C_STEP_RES_CASE, vec![s1, q, ta, sres_b]);
            let inl_body =
                mk_app_many(a, c_scase, &[m_sr, on_m_ret, on_m_req, on_m_tau, on_m_fault]);
            let step_inl = mk_lam(a, 10, s1, inl_body);

            let pr_prax2 = mk_pair(a, ta, s2, pr_a, x2v);
            let inr_prax2 = mk_inr(a, s1, a_s2, pr_prax2);
            let lift_inr_pr = mk_lam(a, 15, s2, inr_prax2);
            let kpra_step = a.mk_app(c_k_step, k_pra);
            let kpra_sr = mk_app2(a, kpra_step, pr_s2, prep);
            let inr_body = mk_app2(a, c_map, lift_inr_pr, kpra_sr);
            let step_inr = mk_lam(a, 11, a_s2, inr_body);

            let sc_step = mk_sum_case(a, s1, a_s2, sres_b, sv, step_inl, step_inr);
            let step_fn = mk_lam_many(a, &[(12, st), (13, opt_p)], sc_step);

            let c_mk = a.mk_const(C_MK_ITREE, vec![st, q, p, tb]);
            let body = mk_app3(a, c_mk, init_st, rec_fn, step_fn);
            Ok(mk_lam_many(a, &[(0, m1_ty), (1, k_ty)], body))
        },
    )?;

    let (itree_handle_def, itree_handle_unfold) = def_and_unfold(
        core,
        C_ITREE_HANDLE,
        5,
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let w = a.ty_var(4);
            let pw = ty_pair(a, p, w);
            vec![
                ty_fun_many(a, &[w, q], pw),
                a.ty_fun(w, w),
                w,
                ty_itree(a, s, q, p, r),
            ]
        },
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let w = a.ty_var(4);
            let opt_p = ty_option(a, p);
            let pw = ty_pair(a, p, w);
            let hs_ty = ty_fun_many(a, &[w, q], pw);
            let hc_ty = a.ty_fun(w, w);
            let m_ty = ty_itree(a, s, q, p, r);
            let sw = ty_pair(a, s, w);
            let sres_sw = ty_step_res(a, sw, q, r);

            let hs = a.mk_fvar(0, hs_ty);
            let hc = a.mk_fvar(1, hc_ty);
            let w0 = a.mk_fvar(2, w);
            let m = a.mk_fvar(3, m_ty);

            let c_init = a.mk_const(C_ITREE_INIT, vec![s, q, p, r]);
            let m_init = a.mk_app(c_init, m);
            let c_rec = a.mk_const(C_ITREE_RECOVER, vec![s, q, p, r]);
            let m_rec = a.mk_app(c_rec, m);
            let c_step = a.mk_const(C_ITREE_STEP, vec![s, q, p, r]);
            let m_step = a.mk_app(c_step, m);

            let init_sw = mk_pair(a, s, w, m_init, w0);

            let swv = a.mk_fvar(10, sw);
            let sv = mk_fst(a, s, w, swv);
            let wv = mk_snd(a, s, w, swv);
            let r_sv = a.mk_app(m_rec, sv);
            let r_wv = a.mk_app(hc, wv);
            let r_pr = mk_pair(a, s, w, r_sv, r_wv);
            let rec_fn = mk_lam(a, 10, sw, r_pr);

            let prep = a.mk_fvar(11, opt_p);
            let sn = a.mk_fvar(12, s);
            let req = a.mk_fvar(13, q);
            let out_pw = mk_app2(a, hs, wv, req);
            let wn = mk_snd(a, p, w, out_pw);
            let on_ret = a.mk_const(C_STEP_RET, vec![sw, q, r]);
            let c_sreq_sw = a.mk_const(C_STEP_REQ, vec![sw, q, r]);
            let pr_sn_wn = mk_pair(a, s, w, sn, wn);
            let req_sw = mk_app2(a, c_sreq_sw, pr_sn_wn, req);
            let on_req = mk_lam_many(a, &[(12, s), (13, q)], req_sw);
            let c_stau_sw = a.mk_const(C_STEP_TAU, vec![sw, q, r]);
            let pr_sn_wv = mk_pair(a, s, w, sn, wv);
            let tau_sw = a.mk_app(c_stau_sw, pr_sn_wv);
            let on_tau = mk_lam(a, 12, s, tau_sw);
            let on_fault = a.mk_const(C_STEP_FAULT, vec![sw, q, r]);
            let m_sr = mk_app2(a, m_step, sv, prep);
            let c_scase = a.mk_const(C_STEP_RES_CASE, vec![s, q, r, sres_sw]);
            let step_body =
                mk_app_many(a, c_scase, &[m_sr, on_ret, on_req, on_tau, on_fault]);
            let step_fn = mk_lam_many(a, &[(10, sw), (11, opt_p)], step_body);

            let c_mk = a.mk_const(C_MK_ITREE, vec![sw, q, p, r]);
            let body = mk_app3(a, c_mk, init_sw, rec_fn, step_fn);
            Ok(mk_lam_many(
                a,
                &[(0, hs_ty), (1, hc_ty), (2, w), (3, m_ty)],
                body,
            ))
        },
    )?;

    let (itree_run_n_def, itree_run_n_unfold) = def_and_unfold(
        core,
        C_ITREE_RUN_N,
        5,
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let w = a.ty_var(4);
            let nat = ty_nat(a);
            let opt_p = ty_option(a, p);
            let pw = ty_pair(a, p, w);
            vec![
                nat,
                ty_itree(a, s, q, p, r),
                ty_fun_many(a, &[w, q], pw),
                s,
                opt_p,
                w,
            ]
        },
        |a| {
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let w = a.ty_var(4);
            let nat = ty_nat(a);
            let opt_p = ty_option(a, p);
            let ev_ty = ty_trace_event(a, q, p, r);
            let tr_ty = ty_list(a, ev_ty);
            let m_ty = ty_itree(a, s, q, p, r);
            let pw_ty = ty_pair(a, p, w);
            let hs_ty = ty_fun_many(a, &[w, q], pw_ty);
            let sw = ty_pair(a, s, w);
            let out_ty = ty_pair(a, tr_ty, sw);
            let fn_ty = ty_fun_many(a, &[s, opt_p, w], out_ty);
            let fe = ty_fail_event(a);

            let fuel = a.mk_fvar(0, nat);
            let m = a.mk_fvar(1, m_ty);
            let hs = a.mk_fvar(2, hs_ty);
            let st = a.mk_fvar(3, s);
            let prep = a.mk_fvar(4, opt_p);
            let wv = a.mk_fvar(5, w);

            let nil_tr = mk_nil(a, ev_ty);
            let s0 = a.mk_fvar(10, s);
            let w0 = a.mk_fvar(12, w);
            let sw0 = mk_pair(a, s, w, s0, w0);
            let base_out = mk_pair(a, tr_ty, sw, nil_tr, sw0);
            let base_fn = mk_lam_many(a, &[(10, s), (11, opt_p), (12, w)], base_out);

            let rec = a.mk_fvar(21, fn_ty);
            let s1 = a.mk_fvar(22, s);
            let p1 = a.mk_fvar(23, opt_p);
            let w1 = a.mk_fvar(24, w);
            let c_mstep = a.mk_const(C_ITREE_STEP, vec![s, q, p, r]);
            let m_step = a.mk_app(c_mstep, m);

            let sw1 = mk_pair(a, s, w, s1, w1);

            let rv = a.mk_fvar(30, r);
            let c_ev_ret = a.mk_const(C_EV_RETURN, vec![q, p, r]);
            let ev_ret = a.mk_app(c_ev_ret, rv);
            let ret_tr = mk_cons(a, ev_ty, ev_ret, nil_tr);
            let ret_out = mk_pair(a, tr_ty, sw, ret_tr, sw1);
            let on_ret = mk_lam(a, 30, r, ret_out);

            let sn = a.mk_fvar(31, s);
            let req = a.mk_fvar(32, q);
            let pw = mk_app2(a, hs, w1, req);
            let rep = mk_fst(a, p, w, pw);
            let wn = mk_snd(a, p, w, pw);
            let some_rep = mk_some(a, p, rep);
            let sub = mk_app3(a, rec, sn, some_rep, wn);
            let c_ev_io = a.mk_const(C_EV_IO, vec![q, p, r]);
            let ev_io = mk_app2(a, c_ev_io, req, rep);
            let sub_tr = mk_fst(a, tr_ty, sw, sub);
            let sub_sw = mk_snd(a, tr_ty, sw, sub);
            let io_tr = mk_cons(a, ev_ty, ev_io, sub_tr);
            let io_out = mk_pair(a, tr_ty, sw, io_tr, sub_sw);
            let on_req = mk_lam_many(a, &[(31, s), (32, q)], io_out);

            let none_p = mk_none(a, p);
            let tau_out = mk_app3(a, rec, sn, none_p, w1);
            let on_tau = mk_lam(a, 31, s, tau_out);

            let fev = a.mk_fvar(33, fe);
            let dom_tag = a.mk_const(C_FAIL_TRACE_DOMAIN_TAG, Vec::new());
            let c_ev_fc = a.mk_const(C_EV_FAIL_CLOSED, vec![q, p, r]);
            let ev_fc = mk_app2(a, c_ev_fc, fev, dom_tag);
            let fc_tr = mk_cons(a, ev_ty, ev_fc, nil_tr);
            let fc_out = mk_pair(a, tr_ty, sw, fc_tr, sw1);
            let on_fault = mk_lam(a, 33, fe, fc_out);

            let m_sr = mk_app2(a, m_step, s1, p1);
            let c_scase = a.mk_const(C_STEP_RES_CASE, vec![s, q, r, out_ty]);
            let step_body =
                mk_app_many(a, c_scase, &[m_sr, on_ret, on_req, on_tau, on_fault]);
            let step_fn = mk_lam_many(
                a,
                &[(20, nat), (21, fn_ty), (22, s), (23, opt_p), (24, w)],
                step_body,
            );

            let run_fn = mk_nat_rec(a, fn_ty, base_fn, step_fn, fuel);
            let body = mk_app3(a, run_fn, st, prep, wv);
            Ok(mk_lam_many(
                a,
                &[(0, nat), (1, m_ty), (2, hs_ty), (3, s), (4, opt_p), (5, w)],
                body,
            ))
        },
    )?;

    // 11. Core reduction, preorder, quotient, and simulation theorems
    let (
        step_res_case_ret,
        step_res_case_req,
        step_res_case_tau,
        step_res_case_fault,
        step_res_cases,
    ) = admit_step_res_case_lemmas(
        core,
        pc,
        step_ret_unfold,
        step_req_unfold,
        step_tau_unfold,
        step_fault_unfold,
        step_res_case_unfold,
    )?;

    let (
        step_res_map_state_ret,
        step_res_map_state_req,
        step_res_map_state_tau,
        step_res_map_state_fault,
        itree_init_mk,
        itree_recover_mk,
        itree_step_mk,
    ) = admit_step_res_map_and_itree_proj_lemmas(
        core,
        pc,
        step_res_map_state_unfold,
        step_res_case_ret,
        step_res_case_req,
        step_res_case_tau,
        step_res_case_fault,
        mk_itree_unfold,
        itree_init_unfold,
        itree_recover_unfold,
        itree_step_unfold,
    )?;

    let (itree_exec_zero, itree_exec_suc) =
        admit_itree_exec_step_lemmas(core, pc, itree_exec_unfold)?;

    let (
        itree_refines_refl,
        itree_refines_trans,
        itree_refines_preserves_safety,
        itree_exact_implies_quotient,
        itree_refines_antisym_equiv,
    ) = admit_preorder_and_quotient_laws(
        core,
        pc,
        itree_refines_unfold,
        itree_quot_refines_unfold,
        itree_safe_unfold,
        itree_trace_equiv_unfold,
    )?;

    let (itree_sim_exec, itree_sim_implies_trace_refines) = admit_itree_sim_lemmas(
        core,
        pc,
        step_res_case_ret,
        step_res_case_req,
        step_res_case_tau,
        step_res_case_fault,
        step_res_cases,
        itree_exec_zero,
        itree_exec_suc,
        itree_fwd_sim_unfold,
        itree_trace_of_unfold,
        itree_refines_unfold,
    )?;

    let (itree_handler_sim_exec, itree_handler_refines_compose) =
        admit_handler_composition_theorems(
            core,
            pc,
            step_res_case_ret,
            step_res_case_req,
            step_res_case_tau,
            step_res_case_fault,
            step_res_cases,
            itree_exec_zero,
            itree_exec_suc,
            handler_simulates_unfold,
            itree_trace_of_unfold,
            itree_safe_unfold,
        )?;

    let req_fs_write_def = req_ctor_defs
        .iter()
        .find(|(id, _)| *id == C_REQ_FS_WRITE)
        .map(|(_, h)| *h)
        .ok_or(CombError::Rule("missing C_REQ_FS_WRITE def"))?;
    let req_proc_spawn_def = req_ctor_defs
        .iter()
        .find(|(id, _)| *id == C_REQ_PROC_SPAWN_TCB)
        .map(|(_, h)| *h)
        .ok_or(CombError::Rule("missing C_REQ_PROC_SPAWN_TCB def"))?;

    let (closed_effects_compose, mine_blocks_fs_write, mine_blocks_proc_spawn_launcher) =
        admit_closed_effects_theorems(
            core,
            pc,
            &eff_req_rec,
            req_fs_write_def,
            req_proc_spawn_def,
            closed_effects_unfold,
            mine_allow_pred_unfold,
            itree_bind_unfold,
            itree_step_mk,
            step_res_case_ret,
            step_res_case_req,
            step_res_case_tau,
            step_res_case_fault,
            step_res_cases,
            step_res_map_state_ret,
            step_res_map_state_req,
            step_res_map_state_tau,
            step_res_map_state_fault,
        )?;

    let fail_closed_preserves_committed_state = admit_fail_closed_theorem(
        core,
        pc,
        fail_closed_external_unfold,
        itree_exec_suc,
        step_res_case_req,
    )?;

    let (itree_bind_ret_right, itree_bind_ret_left, itree_bind_assoc) = admit_monad_laws(
        core,
        pc,
        itree_ret_unfold,
        itree_bind_unfold,
        itree_init_mk,
        itree_recover_mk,
        itree_step_mk,
        step_res_case_ret,
        step_res_case_req,
        step_res_case_tau,
        step_res_case_fault,
        step_res_cases,
        step_res_map_state_ret,
        step_res_map_state_req,
        step_res_map_state_tau,
        step_res_map_state_fault,
        step_res_map_state_unfold,
        itree_fwd_sim_unfold,
        itree_sim_implies_trace_refines,
        itree_refines_antisym_equiv,
    )?;

    Ok(EffectsV2Hashes {
        bv,
        eff_req_rec,
        eff_reply_rec,
        fail_event_rec,
        tbl_leaf_def,
        tbl_leaf_unfold,
        tbl_node_def,
        tbl_node_unfold,
        tbl_empty_def,
        bytes_tree_leaf_def,
        bytes_tree_leaf_unfold,
        bytes_tree_node_def,
        bytes_tree_node_unfold,
        syscall_row_rec,
        abi_row_rec,
        web_api_row_rec,
        wgsl_op_row_rec,
        gpu_dispatch_op_row_rec,
        det_par_hook_rec,
        req_tag_defs,
        req_ctor_defs,
        proc_spawn_holw_seed_def,
        proc_spawn_launcher_def,
        reply_ctor_defs,
        fail_trace_domain_tag_def,
        step_ret_def,
        step_ret_unfold,
        step_req_def,
        step_req_unfold,
        step_tau_def,
        step_tau_unfold,
        step_fault_def,
        step_fault_unfold,
        step_res_case_def,
        step_res_case_unfold,
        step_res_map_state_def,
        step_res_map_state_unfold,
        ev_io_def,
        ev_io_unfold,
        ev_crash_def,
        ev_return_def,
        ev_return_unfold,
        ev_fail_closed_def,
        ev_fail_closed_unfold,
        mk_itree_def,
        mk_itree_unfold,
        itree_init_def,
        itree_init_unfold,
        itree_recover_def,
        itree_recover_unfold,
        itree_step_def,
        itree_step_unfold,
        mk_eff_sig_def,
        mk_eff_sig_unfold,
        sig_tag_of_def,
        sig_tag_of_unfold,
        sig_valid_req_def,
        sig_valid_req_unfold,
        sig_valid_reply_def,
        sig_valid_reply_unfold,
        mk_handler_def,
        mk_handler_unfold,
        handler_step_def,
        handler_step_unfold,
        handler_crash_def,
        handler_crash_unfold,
        itree_exec_def,
        itree_exec_unfold,
        itree_trace_of_def,
        itree_trace_of_unfold,
        itree_trace_equiv_def,
        itree_trace_equiv_unfold,
        itree_refines_def,
        itree_refines_unfold,
        itree_quot_refines_def,
        itree_quot_refines_unfold,
        itree_safe_def,
        itree_safe_unfold,
        handler_simulates_def,
        handler_simulates_unfold,
        itree_fwd_sim_def,
        itree_fwd_sim_unfold,
        closed_effects_def,
        closed_effects_unfold,
        mine_allow_pred_def,
        mine_allow_pred_unfold,
        fail_closed_external_def,
        fail_closed_external_unfold,
        itree_ret_def,
        itree_ret_unfold,
        itree_bind_def,
        itree_bind_unfold,
        itree_handle_def,
        itree_handle_unfold,
        itree_run_n_def,
        itree_run_n_unfold,
        step_res_case_ret,
        step_res_case_req,
        step_res_case_tau,
        step_res_case_fault,
        step_res_cases,
        step_res_map_state_ret,
        step_res_map_state_req,
        step_res_map_state_tau,
        step_res_map_state_fault,
        itree_init_mk,
        itree_recover_mk,
        itree_step_mk,
        itree_exec_zero,
        itree_exec_suc,
        itree_refines_refl,
        itree_refines_trans,
        itree_refines_preserves_safety,
        itree_exact_implies_quotient,
        itree_refines_antisym_equiv,
        itree_sim_exec,
        itree_sim_implies_trace_refines,
        itree_handler_sim_exec,
        itree_handler_refines_compose,
        closed_effects_compose,
        mine_blocks_fs_write,
        mine_blocks_proc_spawn_launcher,
        fail_closed_preserves_committed_state,
        itree_bind_ret_right,
        itree_bind_ret_left,
        itree_bind_assoc,
    })
}

// ============================================================================
// Proof Helpers & Step 2 Lemmas
// ============================================================================

fn or_elim_disch(
    cp: &mut CombProof<'_>,
    l: &LogicHashes,
    th_or: Step,
    p_tm: TermId,
    br_l: Step,
    q_tm: TermId,
    br_r: Step,
) -> Result<Step, CombError> {
    let imp_l = cp.disch(l, p_tm, br_l)?;
    let imp_r = cp.disch(l, q_tm, br_r)?;
    cp.or_elim(l, th_or, imp_l, imp_r)
}

#[allow(clippy::too_many_arguments)]
fn sum_case_inl_step(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    a_ty: TypeId,
    b_ty: TypeId,
    c_ty: TypeId,
    fl: TermId,
    fr: TermId,
    x: TermId,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let tv2 = a.ty_var(2);
        let fl_t = a.ty_fun(tv0, tv2);
        let fr_t = a.ty_fun(tv1, tv2);
        let vx = a.mk_fvar(0, tv0);
        let vfl = a.mk_fvar(1, fl_t);
        let vfr = a.mk_fvar(2, fr_t);
        let inl_x = mk_inl(a, tv0, tv1, vx);
        let lhs = mk_sum_case(a, tv0, tv1, tv2, inl_x, vfl, vfr);
        let rhs = a.mk_app(vfl, vx);
        a.mk_eq_typed(tv2, lhs, rhs)
    };
    let fl_ty = cp.arena_mut().ty_fun(a_ty, c_ty);
    let fr_ty = cp.arena_mut().ty_fun(b_ty, c_ty);
    cp.use_lemma(
        pc.sum_case_inl,
        concl,
        vec![(0, a_ty), (1, b_ty), (2, c_ty)],
        vec![(0, a_ty, x), (1, fl_ty, fl), (2, fr_ty, fr)],
    )
}

#[allow(clippy::too_many_arguments)]
fn sum_case_inr_step(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    a_ty: TypeId,
    b_ty: TypeId,
    c_ty: TypeId,
    fl: TermId,
    fr: TermId,
    y: TermId,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let tv2 = a.ty_var(2);
        let fl_t = a.ty_fun(tv0, tv2);
        let fr_t = a.ty_fun(tv1, tv2);
        let vy = a.mk_fvar(0, tv1);
        let vfl = a.mk_fvar(1, fl_t);
        let vfr = a.mk_fvar(2, fr_t);
        let inr_y = mk_inr(a, tv0, tv1, vy);
        let lhs = mk_sum_case(a, tv0, tv1, tv2, inr_y, vfl, vfr);
        let rhs = a.mk_app(vfr, vy);
        a.mk_eq_typed(tv2, lhs, rhs)
    };
    let fl_ty = cp.arena_mut().ty_fun(a_ty, c_ty);
    let fr_ty = cp.arena_mut().ty_fun(b_ty, c_ty);
    cp.use_lemma(
        pc.sum_case_inr,
        concl,
        vec![(0, a_ty), (1, b_ty), (2, c_ty)],
        vec![(0, b_ty, y), (1, fl_ty, fl), (2, fr_ty, fr)],
    )
}

fn sum_cases_step(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    a_ty: TypeId,
    b_ty: TypeId,
    s_tm: TermId,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let tv0 = a.ty_var(0);
        let tv1 = a.ty_var(1);
        let s01 = ty_sum(a, tv0, tv1);
        let vs = a.mk_fvar(0, s01);
        let va = a.mk_fvar(1, tv0);
        let vb = a.mk_fvar(2, tv1);
        let inl_a = mk_inl(a, tv0, tv1, va);
        let inr_b = mk_inr(a, tv0, tv1, vb);
        let eq_l = a.mk_eq_typed(s01, vs, inl_a);
        let eq_r = a.mk_eq_typed(s01, vs, inr_b);
        let ex_l = mk_c_exists(a, 1, tv0, eq_l);
        let ex_r = mk_c_exists(a, 2, tv1, eq_r);
        mk_c_or(a, ex_l, ex_r)
    };
    let s_ty = ty_sum(cp.arena_mut(), a_ty, b_ty);
    cp.use_lemma(
        pc.sum_cases,
        concl,
        vec![(0, a_ty), (1, b_ty)],
        vec![(0, s_ty, s_tm)],
    )
}

#[allow(clippy::too_many_arguments)]
fn step_res_case_unfold_step(
    cp: &mut CombProof<'_>,
    unfold_hash: Hash,
    ts: TypeId,
    treq: TypeId,
    tret: TypeId,
    tout: TypeId,
    sr: TermId,
    f_ret: TermId,
    f_req: TermId,
    f_tau: TermId,
    f_fault: TermId,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let v0 = a.ty_var(0);
        let v1 = a.ty_var(1);
        let v2 = a.ty_var(2);
        let v3 = a.ty_var(3);
        let fe = ty_fail_event(a);
        let req_p = ty_pair(a, v0, v1);
        let tau_f = ty_sum(a, v0, fe);
        let rest = ty_sum(a, req_p, tau_f);
        let tres = ty_sum(a, v2, rest);
        let f_ret_ty = a.ty_fun(v2, v3);
        let f_req_ty = ty_fun_many(a, &[v0, v1], v3);
        let f_tau_ty = a.ty_fun(v0, v3);
        let f_fault_ty = a.ty_fun(fe, v3);

        let a0 = a.mk_fvar(0, tres);
        let a1 = a.mk_fvar(1, f_ret_ty);
        let a2 = a.mk_fvar(2, f_req_ty);
        let a3 = a.mk_fvar(3, f_tau_ty);
        let a4 = a.mk_fvar(4, f_fault_ty);

        let c = a.mk_const(C_STEP_RES_CASE, vec![v0, v1, v2, v3]);
        let lhs = mk_app_many(a, c, &[a0, a1, a2, a3, a4]);

        let p_var = a.mk_fvar(10, req_p);
        let p_fst = mk_fst(a, v0, v1, p_var);
        let p_snd = mk_snd(a, v0, v1, p_var);
        let app_req = mk_app2(a, a2, p_fst, p_snd);
        let on_req_p = mk_lam(a, 10, req_p, app_req);
        let tf_var = a.mk_fvar(11, tau_f);
        let sc_tf = mk_sum_case(a, v0, fe, v3, tf_var, a3, a4);
        let on_tf = mk_lam(a, 11, tau_f, sc_tf);
        let r_var = a.mk_fvar(12, rest);
        let sc_rest = mk_sum_case(a, req_p, tau_f, v3, r_var, on_req_p, on_tf);
        let on_rest = mk_lam(a, 12, rest, sc_rest);
        let rhs = mk_sum_case(a, v2, rest, v3, a0, a1, on_rest);
        a.mk_eq_typed(v3, lhs, rhs)
    };
    let fe = ty_fail_event(cp.arena_mut());
    let tres = ty_step_res(cp.arena_mut(), ts, treq, tret);
    let f_ret_ty = cp.arena_mut().ty_fun(tret, tout);
    let f_req_ty = ty_fun_many(cp.arena_mut(), &[ts, treq], tout);
    let f_tau_ty = cp.arena_mut().ty_fun(ts, tout);
    let f_fault_ty = cp.arena_mut().ty_fun(fe, tout);
    cp.use_lemma(
        unfold_hash,
        concl,
        vec![(0, ts), (1, treq), (2, tret), (3, tout)],
        vec![
            (0, tres, sr),
            (1, f_ret_ty, f_ret),
            (2, f_req_ty, f_req),
            (3, f_tau_ty, f_tau),
            (4, f_fault_ty, f_fault),
        ],
    )
}

fn admit_step_res_case_lemmas(
    core: &mut Core,
    pc: &ProofCombinatorHashes,
    step_ret_unfold: Hash,
    step_req_unfold: Hash,
    step_tau_unfold: Hash,
    step_fault_unfold: Hash,
    step_res_case_unfold: Hash,
) -> Result<(Hash, Hash, Hash, Hash, Hash), CombError> {
    let l: &LogicHashes = &pc.na.nl.logic;

    let build_on_rest = |a: &mut HolArena,
                         ts: TypeId,
                         treq: TypeId,
                         tout: TypeId,
                         fe: TypeId,
                         req_p: TypeId,
                         tau_f: TypeId,
                         rest: TypeId,
                         fq: TermId,
                         ft: TermId,
                         ff: TermId|
     -> (TermId, TermId, TermId) {
        let p_var = a.mk_fvar(10, req_p);
        let pf = mk_fst(a, ts, treq, p_var);
        let ps = mk_snd(a, ts, treq, p_var);
        let app_fq = mk_app2(a, fq, pf, ps);
        let on_req_p = mk_lam(a, 10, req_p, app_fq);
        let tf_var = a.mk_fvar(11, tau_f);
        let sc_tf = mk_sum_case(a, ts, fe, tout, tf_var, ft, ff);
        let on_tf = mk_lam(a, 11, tau_f, sc_tf);
        let r_var = a.mk_fvar(12, rest);
        let sc_rest = mk_sum_case(a, req_p, tau_f, tout, r_var, on_req_p, on_tf);
        let on_rest = mk_lam(a, 12, rest, sc_rest);
        (on_req_p, on_tf, on_rest)
    };

    // 1. step_res_case_ret
    let step_res_case_ret = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (ts, treq, tret, tout, fe, req_p, tau_f, rest, r, fr, fq, ft, ff, sr) = {
            let a = cp.arena_mut();
            let ts = a.ty_var(0);
            let treq = a.ty_var(1);
            let tret = a.ty_var(2);
            let tout = a.ty_var(3);
            let fe = ty_fail_event(a);
            let req_p = ty_pair(a, ts, treq);
            let tau_f = ty_sum(a, ts, fe);
            let rest = ty_sum(a, req_p, tau_f);
            let fr_t = a.ty_fun(tret, tout);
            let fq_t = ty_fun_many(a, &[ts, treq], tout);
            let ft_t = a.ty_fun(ts, tout);
            let ff_t = a.ty_fun(fe, tout);
            let r = a.mk_fvar(0, tret);
            let fr = a.mk_fvar(1, fr_t);
            let fq = a.mk_fvar(2, fq_t);
            let ft = a.mk_fvar(3, ft_t);
            let ff = a.mk_fvar(4, ff_t);
            let c_sret = a.mk_const(C_STEP_RET, vec![ts, treq, tret]);
            let sr = a.mk_app(c_sret, r);
            (ts, treq, tret, tout, fe, req_p, tau_f, rest, r, fr, fq, ft, ff, sr)
        };
        let u_case = step_res_case_unfold_step(
            cp,
            step_res_case_unfold,
            ts,
            treq,
            tret,
            tout,
            sr,
            fr,
            fq,
            ft,
            ff,
        )?;
        let u_ret = {
            let concl = {
                let a = cp.arena_mut();
                let v0 = a.ty_var(0);
                let v1 = a.ty_var(1);
                let v2 = a.ty_var(2);
                let rp = ty_pair(a, v0, v1);
                let tf = ty_sum(a, v0, fe);
                let rr = ty_sum(a, rp, tf);
                let tsum = ty_sum(a, v2, rr);
                let x = a.mk_fvar(0, v2);
                let c = a.mk_const(C_STEP_RET, vec![v0, v1, v2]);
                let lhs = a.mk_app(c, x);
                let rhs = mk_inl(a, v2, rr, x);
                a.mk_eq_typed(tsum, lhs, rhs)
            };
            cp.use_lemma(
                step_ret_unfold,
                concl,
                vec![(0, ts), (1, treq), (2, tret)],
                vec![(0, tret, r)],
            )?
        };
        let (_, _, on_rest) =
            build_on_rest(cp.arena_mut(), ts, treq, tout, fe, req_p, tau_f, rest, fq, ft, ff);
        let sc_c = cp.arena_mut().mk_const(crate::proof_combinators::C_SUM_CASE, vec![tret, rest, tout]);
        let r_fr = cp.refl(fr)?;
        let r_on = cp.refl(on_rest)?;
        let step2 = cp.app_many_eq(sc_c, &[u_ret, r_fr, r_on])?;
        let step3 = sum_case_inl_step(cp, pc, tret, rest, tout, fr, on_rest, r)?;
        cp.trans_chain(&[u_case, step2, step3])
    })?;

    // 2. step_res_case_req
    let step_res_case_req = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (ts, treq, tret, tout, fe, req_p, tau_f, rest, s, q, fr, fq, ft, ff, sr) = {
            let a = cp.arena_mut();
            let ts = a.ty_var(0);
            let treq = a.ty_var(1);
            let tret = a.ty_var(2);
            let tout = a.ty_var(3);
            let fe = ty_fail_event(a);
            let req_p = ty_pair(a, ts, treq);
            let tau_f = ty_sum(a, ts, fe);
            let rest = ty_sum(a, req_p, tau_f);
            let fr_t = a.ty_fun(tret, tout);
            let fq_t = ty_fun_many(a, &[ts, treq], tout);
            let ft_t = a.ty_fun(ts, tout);
            let ff_t = a.ty_fun(fe, tout);
            let s = a.mk_fvar(0, ts);
            let q = a.mk_fvar(1, treq);
            let fr = a.mk_fvar(2, fr_t);
            let fq = a.mk_fvar(3, fq_t);
            let ft = a.mk_fvar(4, ft_t);
            let ff = a.mk_fvar(5, ff_t);
            let c_sreq = a.mk_const(C_STEP_REQ, vec![ts, treq, tret]);
            let sr = mk_app2(a, c_sreq, s, q);
            (ts, treq, tret, tout, fe, req_p, tau_f, rest, s, q, fr, fq, ft, ff, sr)
        };
        let u_case = step_res_case_unfold_step(
            cp,
            step_res_case_unfold,
            ts,
            treq,
            tret,
            tout,
            sr,
            fr,
            fq,
            ft,
            ff,
        )?;
        let u_req = {
            let concl = {
                let a = cp.arena_mut();
                let v0 = a.ty_var(0);
                let v1 = a.ty_var(1);
                let v2 = a.ty_var(2);
                let rp = ty_pair(a, v0, v1);
                let tf = ty_sum(a, v0, fe);
                let rr = ty_sum(a, rp, tf);
                let tsum = ty_sum(a, v2, rr);
                let xs = a.mk_fvar(0, v0);
                let xq = a.mk_fvar(1, v1);
                let c = a.mk_const(C_STEP_REQ, vec![v0, v1, v2]);
                let lhs = mk_app2(a, c, xs, xq);
                let p = mk_pair(a, v0, v1, xs, xq);
                let inl_p = mk_inl(a, rp, tf, p);
                let rhs = mk_inr(a, v2, rr, inl_p);
                a.mk_eq_typed(tsum, lhs, rhs)
            };
            cp.use_lemma(
                step_req_unfold,
                concl,
                vec![(0, ts), (1, treq), (2, tret)],
                vec![(0, ts, s), (1, treq, q)],
            )?
        };
        let (on_req_p, on_tf, on_rest) =
            build_on_rest(cp.arena_mut(), ts, treq, tout, fe, req_p, tau_f, rest, fq, ft, ff);
        let (pair_sq, inner_inl, sc_c) = {
            let a = cp.arena_mut();
            let pair_sq = mk_pair(a, ts, treq, s, q);
            let inner_inl = mk_inl(a, req_p, tau_f, pair_sq);
            let sc_c = a.mk_const(crate::proof_combinators::C_SUM_CASE, vec![tret, rest, tout]);
            (pair_sq, inner_inl, sc_c)
        };
        let r_fr = cp.refl(fr)?;
        let r_on = cp.refl(on_rest)?;
        let s2 = cp.app_many_eq(sc_c, &[u_req, r_fr, r_on])?;
        let s3 = sum_case_inr_step(cp, pc, tret, rest, tout, fr, on_rest, inner_inl)?;
        let s4 = cp.beta(on_rest, inner_inl)?;
        let s5 = sum_case_inl_step(cp, pc, req_p, tau_f, tout, on_req_p, on_tf, pair_sq)?;
        let s6 = cp.beta(on_req_p, pair_sq)?;
        let fst_eq = cp.fst_pair(l, ts, treq, s, q)?;
        let snd_eq = cp.snd_pair(l, ts, treq, s, q)?;
        let s7 = cp.app2_eq(fq, fst_eq, snd_eq)?;
        cp.trans_chain(&[u_case, s2, s3, s4, s5, s6, s7])
    })?;

    // 3. step_res_case_tau
    let step_res_case_tau = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (ts, treq, tret, tout, fe, req_p, tau_f, rest, s, fr, fq, ft, ff, sr) = {
            let a = cp.arena_mut();
            let ts = a.ty_var(0);
            let treq = a.ty_var(1);
            let tret = a.ty_var(2);
            let tout = a.ty_var(3);
            let fe = ty_fail_event(a);
            let req_p = ty_pair(a, ts, treq);
            let tau_f = ty_sum(a, ts, fe);
            let rest = ty_sum(a, req_p, tau_f);
            let fr_t = a.ty_fun(tret, tout);
            let fq_t = ty_fun_many(a, &[ts, treq], tout);
            let ft_t = a.ty_fun(ts, tout);
            let ff_t = a.ty_fun(fe, tout);
            let s = a.mk_fvar(0, ts);
            let fr = a.mk_fvar(1, fr_t);
            let fq = a.mk_fvar(2, fq_t);
            let ft = a.mk_fvar(3, ft_t);
            let ff = a.mk_fvar(4, ff_t);
            let c_stau = a.mk_const(C_STEP_TAU, vec![ts, treq, tret]);
            let sr = a.mk_app(c_stau, s);
            (ts, treq, tret, tout, fe, req_p, tau_f, rest, s, fr, fq, ft, ff, sr)
        };
        let u_case = step_res_case_unfold_step(
            cp,
            step_res_case_unfold,
            ts,
            treq,
            tret,
            tout,
            sr,
            fr,
            fq,
            ft,
            ff,
        )?;
        let u_tau = {
            let concl = {
                let a = cp.arena_mut();
                let v0 = a.ty_var(0);
                let v1 = a.ty_var(1);
                let v2 = a.ty_var(2);
                let rp = ty_pair(a, v0, v1);
                let tf = ty_sum(a, v0, fe);
                let rr = ty_sum(a, rp, tf);
                let tsum = ty_sum(a, v2, rr);
                let xs = a.mk_fvar(0, v0);
                let c = a.mk_const(C_STEP_TAU, vec![v0, v1, v2]);
                let lhs = a.mk_app(c, xs);
                let t1 = mk_inl(a, v0, fe, xs);
                let t2 = mk_inr(a, rp, tf, t1);
                let rhs = mk_inr(a, v2, rr, t2);
                a.mk_eq_typed(tsum, lhs, rhs)
            };
            cp.use_lemma(
                step_tau_unfold,
                concl,
                vec![(0, ts), (1, treq), (2, tret)],
                vec![(0, ts, s)],
            )?
        };
        let (on_req_p, on_tf, on_rest) =
            build_on_rest(cp.arena_mut(), ts, treq, tout, fe, req_p, tau_f, rest, fq, ft, ff);
        let (inl_s, inr_tf, sc_c) = {
            let a = cp.arena_mut();
            let inl_s = mk_inl(a, ts, fe, s);
            let inr_tf = mk_inr(a, req_p, tau_f, inl_s);
            let sc_c = a.mk_const(crate::proof_combinators::C_SUM_CASE, vec![tret, rest, tout]);
            (inl_s, inr_tf, sc_c)
        };
        let r_fr = cp.refl(fr)?;
        let r_on = cp.refl(on_rest)?;
        let s2 = cp.app_many_eq(sc_c, &[u_tau, r_fr, r_on])?;
        let s3 = sum_case_inr_step(cp, pc, tret, rest, tout, fr, on_rest, inr_tf)?;
        let s4 = cp.beta(on_rest, inr_tf)?;
        let s5 = sum_case_inr_step(cp, pc, req_p, tau_f, tout, on_req_p, on_tf, inl_s)?;
        let s6 = cp.beta(on_tf, inl_s)?;
        let s7 = sum_case_inl_step(cp, pc, ts, fe, tout, ft, ff, s)?;
        cp.trans_chain(&[u_case, s2, s3, s4, s5, s6, s7])
    })?;

    // 4. step_res_case_fault
    let step_res_case_fault = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (ts, treq, tret, tout, fe, req_p, tau_f, rest, ev, fr, fq, ft, ff, sr) = {
            let a = cp.arena_mut();
            let ts = a.ty_var(0);
            let treq = a.ty_var(1);
            let tret = a.ty_var(2);
            let tout = a.ty_var(3);
            let fe = ty_fail_event(a);
            let req_p = ty_pair(a, ts, treq);
            let tau_f = ty_sum(a, ts, fe);
            let rest = ty_sum(a, req_p, tau_f);
            let fr_t = a.ty_fun(tret, tout);
            let fq_t = ty_fun_many(a, &[ts, treq], tout);
            let ft_t = a.ty_fun(ts, tout);
            let ff_t = a.ty_fun(fe, tout);
            let ev = a.mk_fvar(0, fe);
            let fr = a.mk_fvar(1, fr_t);
            let fq = a.mk_fvar(2, fq_t);
            let ft = a.mk_fvar(3, ft_t);
            let ff = a.mk_fvar(4, ff_t);
            let c_sflt = a.mk_const(C_STEP_FAULT, vec![ts, treq, tret]);
            let sr = a.mk_app(c_sflt, ev);
            (ts, treq, tret, tout, fe, req_p, tau_f, rest, ev, fr, fq, ft, ff, sr)
        };
        let u_case = step_res_case_unfold_step(
            cp,
            step_res_case_unfold,
            ts,
            treq,
            tret,
            tout,
            sr,
            fr,
            fq,
            ft,
            ff,
        )?;
        let u_fault = {
            let concl = {
                let a = cp.arena_mut();
                let v0 = a.ty_var(0);
                let v1 = a.ty_var(1);
                let v2 = a.ty_var(2);
                let rp = ty_pair(a, v0, v1);
                let tf = ty_sum(a, v0, fe);
                let rr = ty_sum(a, rp, tf);
                let tsum = ty_sum(a, v2, rr);
                let xev = a.mk_fvar(0, fe);
                let c = a.mk_const(C_STEP_FAULT, vec![v0, v1, v2]);
                let lhs = a.mk_app(c, xev);
                let t1 = mk_inr(a, v0, fe, xev);
                let t2 = mk_inr(a, rp, tf, t1);
                let rhs = mk_inr(a, v2, rr, t2);
                a.mk_eq_typed(tsum, lhs, rhs)
            };
            cp.use_lemma(
                step_fault_unfold,
                concl,
                vec![(0, ts), (1, treq), (2, tret)],
                vec![(0, fe, ev)],
            )?
        };
        let (on_req_p, on_tf, on_rest) =
            build_on_rest(cp.arena_mut(), ts, treq, tout, fe, req_p, tau_f, rest, fq, ft, ff);
        let (inr_ev, inr_tf, sc_c) = {
            let a = cp.arena_mut();
            let inr_ev = mk_inr(a, ts, fe, ev);
            let inr_tf = mk_inr(a, req_p, tau_f, inr_ev);
            let sc_c = a.mk_const(crate::proof_combinators::C_SUM_CASE, vec![tret, rest, tout]);
            (inr_ev, inr_tf, sc_c)
        };
        let r_fr = cp.refl(fr)?;
        let r_on = cp.refl(on_rest)?;
        let s2 = cp.app_many_eq(sc_c, &[u_fault, r_fr, r_on])?;
        let s3 = sum_case_inr_step(cp, pc, tret, rest, tout, fr, on_rest, inr_tf)?;
        let s4 = cp.beta(on_rest, inr_tf)?;
        let s5 = sum_case_inr_step(cp, pc, req_p, tau_f, tout, on_req_p, on_tf, inr_ev)?;
        let s6 = cp.beta(on_tf, inr_ev)?;
        let s7 = sum_case_inr_step(cp, pc, ts, fe, tout, ft, ff, ev)?;
        cp.trans_chain(&[u_case, s2, s3, s4, s5, s6, s7])
    })?;

    // 5. step_res_cases
    let step_res_cases = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (ts, treq, tret, fe, req_p, tau_f, rest, tres, sr) = {
            let a = cp.arena_mut();
            let ts = a.ty_var(0);
            let treq = a.ty_var(1);
            let tret = a.ty_var(2);
            let fe = ty_fail_event(a);
            let req_p = ty_pair(a, ts, treq);
            let tau_f = ty_sum(a, ts, fe);
            let rest = ty_sum(a, req_p, tau_f);
            let tres = ty_sum(a, tret, rest);
            let sr = a.mk_fvar(0, tres);
            (ts, treq, tret, fe, req_p, tau_f, rest, tres, sr)
        };
        let (ex_ret, ex_req, ex_tau, ex_fault) = {
            let a = cp.arena_mut();
            let rv = a.mk_fvar(10, tret);
            let sv = a.mk_fvar(11, ts);
            let qv = a.mk_fvar(12, treq);
            let ev = a.mk_fvar(13, fe);
            let c_ret = a.mk_const(C_STEP_RET, vec![ts, treq, tret]);
            let c_req = a.mk_const(C_STEP_REQ, vec![ts, treq, tret]);
            let c_tau = a.mk_const(C_STEP_TAU, vec![ts, treq, tret]);
            let c_flt = a.mk_const(C_STEP_FAULT, vec![ts, treq, tret]);
            let app_ret = a.mk_app(c_ret, rv);
            let app_req = mk_app2(a, c_req, sv, qv);
            let app_tau = a.mk_app(c_tau, sv);
            let app_flt = a.mk_app(c_flt, ev);
            let eq_ret = a.mk_eq_typed(tres, sr, app_ret);
            let eq_req = a.mk_eq_typed(tres, sr, app_req);
            let eq_tau = a.mk_eq_typed(tres, sr, app_tau);
            let eq_flt = a.mk_eq_typed(tres, sr, app_flt);
            let ex_ret = mk_c_exists(a, 10, tret, eq_ret);
            let ex_req_q = mk_c_exists(a, 12, treq, eq_req);
            let ex_req = mk_c_exists(a, 11, ts, ex_req_q);
            let ex_tau = mk_c_exists(a, 11, ts, eq_tau);
            let ex_fault = mk_c_exists(a, 13, fe, eq_flt);
            (ex_ret, ex_req, ex_tau, ex_fault)
        };
        let d_tf = mk_c_or(cp.arena_mut(), ex_tau, ex_fault);
        let d_rtf = mk_c_or(cp.arena_mut(), ex_req, d_tf);

        let outer = sum_cases_step(cp, pc, tret, rest, sr)?;
        let (rv_b, rest_b) = {
            let a = cp.arena_mut();
            (a.mk_fvar(20, tret), a.mk_fvar(21, rest))
        };
        let eq_sr_inl = {
            let inl_r = mk_inl(cp.arena_mut(), tret, rest, rv_b);
            cp.arena_mut().mk_eq_typed(tres, sr, inl_r)
        };
        let eq_sr_inr = {
            let inr_r = mk_inr(cp.arena_mut(), tret, rest, rest_b);
            cp.arena_mut().mk_eq_typed(tres, sr, inr_r)
        };
        let ex_l_tm = mk_c_exists(cp.arena_mut(), 20, tret, eq_sr_inl);
        let ex_r_tm = mk_c_exists(cp.arena_mut(), 21, rest, eq_sr_inr);

        let br_l = {
            let h_ex = cp.assume(ex_l_tm);
            let h_eq = cp.assume(eq_sr_inl);
            let u_ret = {
                let concl = {
                    let a = cp.arena_mut();
                    let v0 = a.ty_var(0);
                    let v1 = a.ty_var(1);
                    let v2 = a.ty_var(2);
                    let rp = ty_pair(a, v0, v1);
                    let tf = ty_sum(a, v0, fe);
                    let rr = ty_sum(a, rp, tf);
                    let tsum = ty_sum(a, v2, rr);
                    let x = a.mk_fvar(0, v2);
                    let c = a.mk_const(C_STEP_RET, vec![v0, v1, v2]);
                    let lhs = a.mk_app(c, x);
                    let rhs = mk_inl(a, v2, rr, x);
                    a.mk_eq_typed(tsum, lhs, rhs)
                };
                cp.use_lemma(
                    step_ret_unfold,
                    concl,
                    vec![(0, ts), (1, treq), (2, tret)],
                    vec![(0, tret, rv_b)],
                )?
            };
            let u_sym = cp.sym(u_ret)?;
            let sr_eq_ret = cp.trans(h_eq, u_sym)?;
            let pred = {
                let a = cp.arena_mut();
                let rv = a.mk_fvar(10, tret);
                let c_ret = a.mk_const(C_STEP_RET, vec![ts, treq, tret]);
                let app = a.mk_app(c_ret, rv);
                let eq = a.mk_eq_typed(tres, sr, app);
                mk_lam(a, 10, tret, eq)
            };
            let w_ex = cp.exists_intro(l, tret, pred, rv_b, sr_eq_ret)?;
            let goal = cp.or_intro_l(l, w_ex, d_rtf)?;
            cp.exists_elim(l, h_ex, 20, tret, goal)?
        };

        let br_r = {
            let h_ex_r = cp.assume(ex_r_tm);
            let h_eq_r = cp.assume(eq_sr_inr);
            let mid = sum_cases_step(cp, pc, req_p, tau_f, rest_b)?;
            let (p_b, tf_b) = {
                let a = cp.arena_mut();
                (a.mk_fvar(22, req_p), a.mk_fvar(23, tau_f))
            };
            let eq_rest_inl = {
                let t = mk_inl(cp.arena_mut(), req_p, tau_f, p_b);
                cp.arena_mut().mk_eq_typed(rest, rest_b, t)
            };
            let eq_rest_inr = {
                let t = mk_inr(cp.arena_mut(), req_p, tau_f, tf_b);
                cp.arena_mut().mk_eq_typed(rest, rest_b, t)
            };
            let ex_ml_tm = mk_c_exists(cp.arena_mut(), 22, req_p, eq_rest_inl);
            let ex_mr_tm = mk_c_exists(cp.arena_mut(), 23, tau_f, eq_rest_inr);

            let br_ml = {
                let h_ex = cp.assume(ex_ml_tm);
                let h_eq = cp.assume(eq_rest_inl);
                let fst_p = mk_fst(cp.arena_mut(), ts, treq, p_b);
                let snd_p = mk_snd(cp.arena_mut(), ts, treq, p_b);
                let surj_p = cp.pair_surj(l, ts, treq, p_b)?;
                let surj_sym = cp.sym(surj_p)?;
                let inl_c =
                    cp.arena_mut().mk_const(crate::proof_combinators::C_INL, vec![req_p, tau_f]);
                let inl_eq = cp.app_eq(inl_c, surj_sym)?;
                let rest_eq = cp.trans(h_eq, inl_eq)?;
                let inr_c =
                    cp.arena_mut().mk_const(crate::proof_combinators::C_INR, vec![tret, rest]);
                let app_inr = cp.app_eq(inr_c, rest_eq)?;
                let sr_eq_1 = cp.trans(h_eq_r, app_inr)?;
                let u_req = {
                    let concl = {
                        let a = cp.arena_mut();
                        let v0 = a.ty_var(0);
                        let v1 = a.ty_var(1);
                        let v2 = a.ty_var(2);
                        let rp = ty_pair(a, v0, v1);
                        let tf = ty_sum(a, v0, fe);
                        let rr = ty_sum(a, rp, tf);
                        let tsum = ty_sum(a, v2, rr);
                        let xs = a.mk_fvar(0, v0);
                        let xq = a.mk_fvar(1, v1);
                        let c = a.mk_const(C_STEP_REQ, vec![v0, v1, v2]);
                        let lhs = mk_app2(a, c, xs, xq);
                        let p = mk_pair(a, v0, v1, xs, xq);
                        let inl_p = mk_inl(a, rp, tf, p);
                        let rhs = mk_inr(a, v2, rr, inl_p);
                        a.mk_eq_typed(tsum, lhs, rhs)
                    };
                    cp.use_lemma(
                        step_req_unfold,
                        concl,
                        vec![(0, ts), (1, treq), (2, tret)],
                        vec![(0, ts, fst_p), (1, treq, snd_p)],
                    )?
                };
                let u_req_s = cp.sym(u_req)?;
                let sr_eq_req = cp.trans(sr_eq_1, u_req_s)?;
                let pred_q = {
                    let a = cp.arena_mut();
                    let qv = a.mk_fvar(12, treq);
                    let c_req = a.mk_const(C_STEP_REQ, vec![ts, treq, tret]);
                    let app = mk_app2(a, c_req, fst_p, qv);
                    let eq = a.mk_eq_typed(tres, sr, app);
                    mk_lam(a, 12, treq, eq)
                };
                let w_q = cp.exists_intro(l, treq, pred_q, snd_p, sr_eq_req)?;
                let pred_s = {
                    let a = cp.arena_mut();
                    let sv = a.mk_fvar(11, ts);
                    let qv = a.mk_fvar(12, treq);
                    let c_req = a.mk_const(C_STEP_REQ, vec![ts, treq, tret]);
                    let app = mk_app2(a, c_req, sv, qv);
                    let eq_q = a.mk_eq_typed(tres, sr, app);
                    let ex_q = mk_c_exists(a, 12, treq, eq_q);
                    mk_lam(a, 11, ts, ex_q)
                };
                let w_sq = cp.exists_intro(l, ts, pred_s, fst_p, w_q)?;
                let g1 = cp.or_intro_l(l, w_sq, d_tf)?;
                let g2 = cp.or_intro_r(l, ex_ret, g1)?;
                cp.exists_elim(l, h_ex, 22, req_p, g2)?
            };

            let br_mr = {
                let h_ex = cp.assume(ex_mr_tm);
                let h_eq = cp.assume(eq_rest_inr);
                let inner = sum_cases_step(cp, pc, ts, fe, tf_b)?;
                let (s_b, ev_b) = {
                    let a = cp.arena_mut();
                    (a.mk_fvar(24, ts), a.mk_fvar(25, fe))
                };
                let eq_tf_inl = {
                    let t = mk_inl(cp.arena_mut(), ts, fe, s_b);
                    cp.arena_mut().mk_eq_typed(tau_f, tf_b, t)
                };
                let eq_tf_inr = {
                    let t = mk_inr(cp.arena_mut(), ts, fe, ev_b);
                    cp.arena_mut().mk_eq_typed(tau_f, tf_b, t)
                };
                let ex_il_tm = mk_c_exists(cp.arena_mut(), 24, ts, eq_tf_inl);
                let ex_ir_tm = mk_c_exists(cp.arena_mut(), 25, fe, eq_tf_inr);

                let inr_tf_c =
                    cp.arena_mut().mk_const(crate::proof_combinators::C_INR, vec![req_p, tau_f]);
                let inr_rest_c =
                    cp.arena_mut().mk_const(crate::proof_combinators::C_INR, vec![tret, rest]);

                let br_il = {
                    let h_ex_i = cp.assume(ex_il_tm);
                    let h_eq_i = cp.assume(eq_tf_inl);
                    let a1 = cp.app_eq(inr_tf_c, h_eq_i)?;
                    let r1 = cp.trans(h_eq, a1)?;
                    let a2 = cp.app_eq(inr_rest_c, r1)?;
                    let r2 = cp.trans(h_eq_r, a2)?;
                    let u_tau = {
                        let concl = {
                            let a = cp.arena_mut();
                            let v0 = a.ty_var(0);
                            let v1 = a.ty_var(1);
                            let v2 = a.ty_var(2);
                            let rp = ty_pair(a, v0, v1);
                            let tf = ty_sum(a, v0, fe);
                            let rr = ty_sum(a, rp, tf);
                            let tsum = ty_sum(a, v2, rr);
                            let xs = a.mk_fvar(0, v0);
                            let c = a.mk_const(C_STEP_TAU, vec![v0, v1, v2]);
                            let lhs = a.mk_app(c, xs);
                            let t1 = mk_inl(a, v0, fe, xs);
                            let t2 = mk_inr(a, rp, tf, t1);
                            let rhs = mk_inr(a, v2, rr, t2);
                            a.mk_eq_typed(tsum, lhs, rhs)
                        };
                        cp.use_lemma(
                            step_tau_unfold,
                            concl,
                            vec![(0, ts), (1, treq), (2, tret)],
                            vec![(0, ts, s_b)],
                        )?
                    };
                    let u_s = cp.sym(u_tau)?;
                    let sr_eq_tau = cp.trans(r2, u_s)?;
                    let pred_s = {
                        let a = cp.arena_mut();
                        let sv = a.mk_fvar(11, ts);
                        let c_tau = a.mk_const(C_STEP_TAU, vec![ts, treq, tret]);
                        let app = a.mk_app(c_tau, sv);
                        let eq = a.mk_eq_typed(tres, sr, app);
                        mk_lam(a, 11, ts, eq)
                    };
                    let w_s = cp.exists_intro(l, ts, pred_s, s_b, sr_eq_tau)?;
                    let g1 = cp.or_intro_l(l, w_s, ex_fault)?;
                    let g2 = cp.or_intro_r(l, ex_req, g1)?;
                    let g3 = cp.or_intro_r(l, ex_ret, g2)?;
                    cp.exists_elim(l, h_ex_i, 24, ts, g3)?
                };

                let br_ir = {
                    let h_ex_i = cp.assume(ex_ir_tm);
                    let h_eq_i = cp.assume(eq_tf_inr);
                    let a1 = cp.app_eq(inr_tf_c, h_eq_i)?;
                    let r1 = cp.trans(h_eq, a1)?;
                    let a2 = cp.app_eq(inr_rest_c, r1)?;
                    let r2 = cp.trans(h_eq_r, a2)?;
                    let u_flt = {
                        let concl = {
                            let a = cp.arena_mut();
                            let v0 = a.ty_var(0);
                            let v1 = a.ty_var(1);
                            let v2 = a.ty_var(2);
                            let rp = ty_pair(a, v0, v1);
                            let tf = ty_sum(a, v0, fe);
                            let rr = ty_sum(a, rp, tf);
                            let tsum = ty_sum(a, v2, rr);
                            let xev = a.mk_fvar(0, fe);
                            let c = a.mk_const(C_STEP_FAULT, vec![v0, v1, v2]);
                            let lhs = a.mk_app(c, xev);
                            let t1 = mk_inr(a, v0, fe, xev);
                            let t2 = mk_inr(a, rp, tf, t1);
                            let rhs = mk_inr(a, v2, rr, t2);
                            a.mk_eq_typed(tsum, lhs, rhs)
                        };
                        cp.use_lemma(
                            step_fault_unfold,
                            concl,
                            vec![(0, ts), (1, treq), (2, tret)],
                            vec![(0, fe, ev_b)],
                        )?
                    };
                    let u_s = cp.sym(u_flt)?;
                    let sr_eq_flt = cp.trans(r2, u_s)?;
                    let pred_e = {
                        let a = cp.arena_mut();
                        let ev = a.mk_fvar(13, fe);
                        let c_flt = a.mk_const(C_STEP_FAULT, vec![ts, treq, tret]);
                        let app = a.mk_app(c_flt, ev);
                        let eq = a.mk_eq_typed(tres, sr, app);
                        mk_lam(a, 13, fe, eq)
                    };
                    let w_e = cp.exists_intro(l, fe, pred_e, ev_b, sr_eq_flt)?;
                    let g1 = cp.or_intro_r(l, ex_tau, w_e)?;
                    let g2 = cp.or_intro_r(l, ex_req, g1)?;
                    let g3 = cp.or_intro_r(l, ex_ret, g2)?;
                    cp.exists_elim(l, h_ex_i, 25, fe, g3)?
                };

                let d_inner = or_elim_disch(cp, l, inner, ex_il_tm, br_il, ex_ir_tm, br_ir)?;
                cp.exists_elim(l, h_ex, 23, tau_f, d_inner)?
            };

            let d_mid = or_elim_disch(cp, l, mid, ex_ml_tm, br_ml, ex_mr_tm, br_mr)?;
            cp.exists_elim(l, h_ex_r, 21, rest, d_mid)?
        };

        or_elim_disch(cp, l, outer, ex_l_tm, br_l, ex_r_tm, br_r)
    })?;

    Ok((
        step_res_case_ret,
        step_res_case_req,
        step_res_case_tau,
        step_res_case_fault,
        step_res_cases,
    ))
}

#[allow(clippy::too_many_arguments)]
fn use_step_res_case_ret(
    cp: &mut CombProof<'_>,
    h: Hash,
    ts: TypeId,
    treq: TypeId,
    tret: TypeId,
    tout: TypeId,
    r: TermId,
    fr: TermId,
    fq: TermId,
    ft: TermId,
    ff: TermId,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let v0 = a.ty_var(0);
        let v1 = a.ty_var(1);
        let v2 = a.ty_var(2);
        let v3 = a.ty_var(3);
        let fe = ty_fail_event(a);
        let fr_t = a.ty_fun(v2, v3);
        let fq_t = ty_fun_many(a, &[v0, v1], v3);
        let ft_t = a.ty_fun(v0, v3);
        let ff_t = a.ty_fun(fe, v3);
        let xr = a.mk_fvar(0, v2);
        let xfr = a.mk_fvar(1, fr_t);
        let xfq = a.mk_fvar(2, fq_t);
        let xft = a.mk_fvar(3, ft_t);
        let xff = a.mk_fvar(4, ff_t);
        let c_ret = a.mk_const(C_STEP_RET, vec![v0, v1, v2]);
        let sr = a.mk_app(c_ret, xr);
        let c_case = a.mk_const(C_STEP_RES_CASE, vec![v0, v1, v2, v3]);
        let lhs = mk_app_many(a, c_case, &[sr, xfr, xfq, xft, xff]);
        let rhs = a.mk_app(xfr, xr);
        a.mk_eq_typed(v3, lhs, rhs)
    };
    let fe = ty_fail_event(cp.arena_mut());
    let fr_ty = cp.arena_mut().ty_fun(tret, tout);
    let fq_ty = ty_fun_many(cp.arena_mut(), &[ts, treq], tout);
    let ft_ty = cp.arena_mut().ty_fun(ts, tout);
    let ff_ty = cp.arena_mut().ty_fun(fe, tout);
    cp.use_lemma(
        h,
        concl,
        vec![(0, ts), (1, treq), (2, tret), (3, tout)],
        vec![
            (0, tret, r),
            (1, fr_ty, fr),
            (2, fq_ty, fq),
            (3, ft_ty, ft),
            (4, ff_ty, ff),
        ],
    )
}

#[allow(clippy::too_many_arguments)]
fn use_step_res_case_req(
    cp: &mut CombProof<'_>,
    h: Hash,
    ts: TypeId,
    treq: TypeId,
    tret: TypeId,
    tout: TypeId,
    s: TermId,
    q: TermId,
    fr: TermId,
    fq: TermId,
    ft: TermId,
    ff: TermId,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let v0 = a.ty_var(0);
        let v1 = a.ty_var(1);
        let v2 = a.ty_var(2);
        let v3 = a.ty_var(3);
        let fe = ty_fail_event(a);
        let fr_t = a.ty_fun(v2, v3);
        let fq_t = ty_fun_many(a, &[v0, v1], v3);
        let ft_t = a.ty_fun(v0, v3);
        let ff_t = a.ty_fun(fe, v3);
        let xs = a.mk_fvar(0, v0);
        let xq = a.mk_fvar(1, v1);
        let xfr = a.mk_fvar(2, fr_t);
        let xfq = a.mk_fvar(3, fq_t);
        let xft = a.mk_fvar(4, ft_t);
        let xff = a.mk_fvar(5, ff_t);
        let c_req = a.mk_const(C_STEP_REQ, vec![v0, v1, v2]);
        let sr = mk_app2(a, c_req, xs, xq);
        let c_case = a.mk_const(C_STEP_RES_CASE, vec![v0, v1, v2, v3]);
        let lhs = mk_app_many(a, c_case, &[sr, xfr, xfq, xft, xff]);
        let rhs = mk_app2(a, xfq, xs, xq);
        a.mk_eq_typed(v3, lhs, rhs)
    };
    let fe = ty_fail_event(cp.arena_mut());
    let fr_ty = cp.arena_mut().ty_fun(tret, tout);
    let fq_ty = ty_fun_many(cp.arena_mut(), &[ts, treq], tout);
    let ft_ty = cp.arena_mut().ty_fun(ts, tout);
    let ff_ty = cp.arena_mut().ty_fun(fe, tout);
    cp.use_lemma(
        h,
        concl,
        vec![(0, ts), (1, treq), (2, tret), (3, tout)],
        vec![
            (0, ts, s),
            (1, treq, q),
            (2, fr_ty, fr),
            (3, fq_ty, fq),
            (4, ft_ty, ft),
            (5, ff_ty, ff),
        ],
    )
}

#[allow(clippy::too_many_arguments)]
fn use_step_res_case_tau(
    cp: &mut CombProof<'_>,
    h: Hash,
    ts: TypeId,
    treq: TypeId,
    tret: TypeId,
    tout: TypeId,
    s: TermId,
    fr: TermId,
    fq: TermId,
    ft: TermId,
    ff: TermId,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let v0 = a.ty_var(0);
        let v1 = a.ty_var(1);
        let v2 = a.ty_var(2);
        let v3 = a.ty_var(3);
        let fe = ty_fail_event(a);
        let fr_t = a.ty_fun(v2, v3);
        let fq_t = ty_fun_many(a, &[v0, v1], v3);
        let ft_t = a.ty_fun(v0, v3);
        let ff_t = a.ty_fun(fe, v3);
        let xs = a.mk_fvar(0, v0);
        let xfr = a.mk_fvar(1, fr_t);
        let xfq = a.mk_fvar(2, fq_t);
        let xft = a.mk_fvar(3, ft_t);
        let xff = a.mk_fvar(4, ff_t);
        let c_tau = a.mk_const(C_STEP_TAU, vec![v0, v1, v2]);
        let sr = a.mk_app(c_tau, xs);
        let c_case = a.mk_const(C_STEP_RES_CASE, vec![v0, v1, v2, v3]);
        let lhs = mk_app_many(a, c_case, &[sr, xfr, xfq, xft, xff]);
        let rhs = a.mk_app(xft, xs);
        a.mk_eq_typed(v3, lhs, rhs)
    };
    let fe = ty_fail_event(cp.arena_mut());
    let fr_ty = cp.arena_mut().ty_fun(tret, tout);
    let fq_ty = ty_fun_many(cp.arena_mut(), &[ts, treq], tout);
    let ft_ty = cp.arena_mut().ty_fun(ts, tout);
    let ff_ty = cp.arena_mut().ty_fun(fe, tout);
    cp.use_lemma(
        h,
        concl,
        vec![(0, ts), (1, treq), (2, tret), (3, tout)],
        vec![
            (0, ts, s),
            (1, fr_ty, fr),
            (2, fq_ty, fq),
            (3, ft_ty, ft),
            (4, ff_ty, ff),
        ],
    )
}

#[allow(clippy::too_many_arguments)]
fn use_step_res_case_fault(
    cp: &mut CombProof<'_>,
    h: Hash,
    ts: TypeId,
    treq: TypeId,
    tret: TypeId,
    tout: TypeId,
    ev: TermId,
    fr: TermId,
    fq: TermId,
    ft: TermId,
    ff: TermId,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let v0 = a.ty_var(0);
        let v1 = a.ty_var(1);
        let v2 = a.ty_var(2);
        let v3 = a.ty_var(3);
        let fe = ty_fail_event(a);
        let fr_t = a.ty_fun(v2, v3);
        let fq_t = ty_fun_many(a, &[v0, v1], v3);
        let ft_t = a.ty_fun(v0, v3);
        let ff_t = a.ty_fun(fe, v3);
        let xev = a.mk_fvar(0, fe);
        let xfr = a.mk_fvar(1, fr_t);
        let xfq = a.mk_fvar(2, fq_t);
        let xft = a.mk_fvar(3, ft_t);
        let xff = a.mk_fvar(4, ff_t);
        let c_flt = a.mk_const(C_STEP_FAULT, vec![v0, v1, v2]);
        let sr = a.mk_app(c_flt, xev);
        let c_case = a.mk_const(C_STEP_RES_CASE, vec![v0, v1, v2, v3]);
        let lhs = mk_app_many(a, c_case, &[sr, xfr, xfq, xft, xff]);
        let rhs = a.mk_app(xff, xev);
        a.mk_eq_typed(v3, lhs, rhs)
    };
    let fe = ty_fail_event(cp.arena_mut());
    let fr_ty = cp.arena_mut().ty_fun(tret, tout);
    let fq_ty = ty_fun_many(cp.arena_mut(), &[ts, treq], tout);
    let ft_ty = cp.arena_mut().ty_fun(ts, tout);
    let ff_ty = cp.arena_mut().ty_fun(fe, tout);
    cp.use_lemma(
        h,
        concl,
        vec![(0, ts), (1, treq), (2, tret), (3, tout)],
        vec![
            (0, fe, ev),
            (1, fr_ty, fr),
            (2, fq_ty, fq),
            (3, ft_ty, ft),
            (4, ff_ty, ff),
        ],
    )
}

#[allow(clippy::too_many_arguments)]
fn use_itree_refines_unfold(
    cp: &mut CombProof<'_>,
    unfold_hash: Hash,
    s1: TypeId,
    s2: TypeId,
    q: TypeId,
    p: TypeId,
    r: TypeId,
    w: TypeId,
    sig: TermId,
    h: TermId,
    m1: TermId,
    m2: TermId,
    wv: TermId,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let v0 = a.ty_var(0);
        let v1 = a.ty_var(1);
        let v2 = a.ty_var(2);
        let v3 = a.ty_var(3);
        let v4 = a.ty_var(4);
        let v5 = a.ty_var(5);
        let b = a.ty_bool();
        let sig_ty = ty_eff_sig(a, v2, v3);
        let h_ty = ty_handler(a, v5, v2, v3);
        let m1_ty = ty_itree(a, v0, v2, v3, v4);
        let m2_ty = ty_itree(a, v1, v2, v3, v4);
        let t_ty = ty_trace(a, v2, v3, v4);
        let x0 = a.mk_fvar(0, sig_ty);
        let x1 = a.mk_fvar(1, h_ty);
        let x2 = a.mk_fvar(2, m1_ty);
        let x3 = a.mk_fvar(3, m2_ty);
        let x4 = a.mk_fvar(4, v5);
        let xt = a.mk_fvar(10, t_ty);
        let c_ref = a.mk_const(C_ITREE_REFINES, vec![v0, v1, v2, v3, v4, v5]);
        let lhs = mk_app_many(a, c_ref, &[x0, x1, x2, x3, x4]);
        let c1 = a.mk_const(C_ITREE_TRACE_OF, vec![v0, v2, v3, v4, v5]);
        let t1 = mk_app_many(a, c1, &[x0, x1, x2, x4, xt]);
        let c2 = a.mk_const(C_ITREE_TRACE_OF, vec![v1, v2, v3, v4, v5]);
        let t2 = mk_app_many(a, c2, &[x0, x1, x3, x4, xt]);
        let imp = mk_c_imp(a, t1, t2);
        let rhs = mk_c_forall(a, 10, t_ty, imp);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let sig_ty = ty_eff_sig(cp.arena_mut(), q, p);
    let h_ty = ty_handler(cp.arena_mut(), w, q, p);
    let m1_ty = ty_itree(cp.arena_mut(), s1, q, p, r);
    let m2_ty = ty_itree(cp.arena_mut(), s2, q, p, r);
    cp.use_lemma(
        unfold_hash,
        concl,
        vec![(0, s1), (1, s2), (2, q), (3, p), (4, r), (5, w)],
        vec![
            (0, sig_ty, sig),
            (1, h_ty, h),
            (2, m1_ty, m1),
            (3, m2_ty, m2),
            (4, w, wv),
        ],
    )
}

#[allow(clippy::too_many_arguments)]
fn use_itree_safe_unfold(
    cp: &mut CombProof<'_>,
    unfold_hash: Hash,
    s: TypeId,
    q: TypeId,
    p: TypeId,
    r: TypeId,
    w: TypeId,
    sig: TermId,
    h: TermId,
    m: TermId,
    wv: TermId,
    pred: TermId,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let v0 = a.ty_var(0);
        let v1 = a.ty_var(1);
        let v2 = a.ty_var(2);
        let v3 = a.ty_var(3);
        let v4 = a.ty_var(4);
        let b = a.ty_bool();
        let sig_ty = ty_eff_sig(a, v1, v2);
        let h_ty = ty_handler(a, v4, v1, v2);
        let m_ty = ty_itree(a, v0, v1, v2, v3);
        let t_ty = ty_trace(a, v1, v2, v3);
        let p_ty = a.ty_fun(t_ty, b);
        let x0 = a.mk_fvar(0, sig_ty);
        let x1 = a.mk_fvar(1, h_ty);
        let x2 = a.mk_fvar(2, m_ty);
        let x3 = a.mk_fvar(3, v4);
        let x4 = a.mk_fvar(4, p_ty);
        let xt = a.mk_fvar(10, t_ty);
        let c_s = a.mk_const(C_ITREE_SAFE, vec![v0, v1, v2, v3, v4]);
        let lhs = mk_app_many(a, c_s, &[x0, x1, x2, x3, x4]);
        let c_t = a.mk_const(C_ITREE_TRACE_OF, vec![v0, v1, v2, v3, v4]);
        let tof = mk_app_many(a, c_t, &[x0, x1, x2, x3, xt]);
        let px = a.mk_app(x4, xt);
        let imp = mk_c_imp(a, tof, px);
        let rhs = mk_c_forall(a, 10, t_ty, imp);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let b = cp.arena().ty_bool();
    let sig_ty = ty_eff_sig(cp.arena_mut(), q, p);
    let h_ty = ty_handler(cp.arena_mut(), w, q, p);
    let m_ty = ty_itree(cp.arena_mut(), s, q, p, r);
    let tr_ty = ty_trace(cp.arena_mut(), q, p, r);
    let p_ty = cp.arena_mut().ty_fun(tr_ty, b);
    cp.use_lemma(
        unfold_hash,
        concl,
        vec![(0, s), (1, q), (2, p), (3, r), (4, w)],
        vec![
            (0, sig_ty, sig),
            (1, h_ty, h),
            (2, m_ty, m),
            (3, w, wv),
            (4, p_ty, pred),
        ],
    )
}

#[allow(clippy::too_many_arguments)]
fn use_itree_trace_of_unfold(
    cp: &mut CombProof<'_>,
    unfold_hash: Hash,
    s: TypeId,
    q: TypeId,
    p: TypeId,
    r: TypeId,
    w: TypeId,
    sig: TermId,
    h: TermId,
    m: TermId,
    wv: TermId,
    tr: TermId,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let vs = a.ty_var(0);
        let vq = a.ty_var(1);
        let vp = a.ty_var(2);
        let vr = a.ty_var(3);
        let vw = a.ty_var(4);
        let b = a.ty_bool();
        let nat = ty_nat(a);
        let t_ty = ty_trace(a, vq, vp, vr);
        let sig_ty = ty_eff_sig(a, vq, vp);
        let h_ty = ty_handler(a, vw, vq, vp);
        let m_ty = ty_itree(a, vs, vq, vp, vr);
        let x0 = a.mk_fvar(0, sig_ty);
        let x1 = a.mk_fvar(1, h_ty);
        let x2 = a.mk_fvar(2, m_ty);
        let x3 = a.mk_fvar(3, vw);
        let x4 = a.mk_fvar(4, t_ty);
        let c_t = a.mk_const(C_ITREE_TRACE_OF, vec![vs, vq, vp, vr, vw]);
        let lhs = mk_app_many(a, c_t, &[x0, x1, x2, x3, x4]);
        let fv = a.mk_fvar(10, nat);
        let so = a.mk_fvar(11, vs);
        let wo = a.mk_fvar(12, vw);
        let c_in = a.mk_const(C_ITREE_INIT, vec![vs, vq, vp, vr]);
        let init_s = a.mk_app(c_in, x2);
        let none_p = mk_none(a, vp);
        let c_ex = a.mk_const(C_ITREE_EXEC, vec![vs, vq, vp, vr, vw]);
        let ex = mk_app_many(a, c_ex, &[x0, x1, x2, fv, init_s, none_p, x3, x4, so, wo]);
        let e1 = mk_c_exists(a, 12, vw, ex);
        let e2 = mk_c_exists(a, 11, vs, e1);
        let rhs = mk_c_exists(a, 10, nat, e2);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let sig_ty = ty_eff_sig(cp.arena_mut(), q, p);
    let h_ty = ty_handler(cp.arena_mut(), w, q, p);
    let m_ty = ty_itree(cp.arena_mut(), s, q, p, r);
    let tr_ty = ty_trace(cp.arena_mut(), q, p, r);
    cp.use_lemma(
        unfold_hash,
        concl,
        vec![(0, s), (1, q), (2, p), (3, r), (4, w)],
        vec![
            (0, sig_ty, sig),
            (1, h_ty, h),
            (2, m_ty, m),
            (3, w, wv),
            (4, tr_ty, tr),
        ],
    )
}

fn admit_preorder_and_quotient_laws(
    core: &mut Core,
    pc: &ProofCombinatorHashes,
    itree_refines_unfold: Hash,
    itree_quot_refines_unfold: Hash,
    itree_safe_unfold: Hash,
    itree_trace_equiv_unfold: Hash,
) -> Result<(Hash, Hash, Hash, Hash, Hash), CombError> {
    let l: &LogicHashes = &pc.na.nl.logic;

    // 1. itree_refines_refl
    let itree_refines_refl = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s, q, p, r, w, sig, h, m, wv, tr_ty, t_m) = {
            let a = cp.arena_mut();
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let w = a.ty_var(4);
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let m_ty = ty_itree(a, s, q, p, r);
            let tr_ty = ty_trace(a, q, p, r);
            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let m = a.mk_fvar(2, m_ty);
            let wv = a.mk_fvar(3, w);
            let tr = a.mk_fvar(10, tr_ty);
            let c_tof = a.mk_const(C_ITREE_TRACE_OF, vec![s, q, p, r, w]);
            let t_m = mk_app_many(a, c_tof, &[sig, h, m, wv, tr]);
            (s, q, p, r, w, sig, h, m, wv, tr_ty, t_m)
        };
        let u_ref = use_itree_refines_unfold(cp, itree_refines_unfold, s, s, q, p, r, w, sig, h, m, m, wv)?;
        let h_tm = cp.assume(t_m);
        let imp = cp.disch(l, t_m, h_tm)?;
        let fa = cp.forall_intro(l, 10, tr_ty, imp)?;
        cp.eq_mp_rev(u_ref, fa)
    })?;

    // 2. itree_refines_trans
    let itree_refines_trans = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s1, s2, s3, q, p, r, w, sig, h, m1, m2, m3, wv, tr_ty, tr, ref12, ref23, t1) = {
            let a = cp.arena_mut();
            let s1 = a.ty_var(0);
            let s2 = a.ty_var(1);
            let s3 = a.ty_var(2);
            let q = a.ty_var(3);
            let p = a.ty_var(4);
            let r = a.ty_var(5);
            let w = a.ty_var(6);
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let m1_ty = ty_itree(a, s1, q, p, r);
            let m2_ty = ty_itree(a, s2, q, p, r);
            let m3_ty = ty_itree(a, s3, q, p, r);
            let tr_ty = ty_trace(a, q, p, r);
            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let m1 = a.mk_fvar(2, m1_ty);
            let m2 = a.mk_fvar(3, m2_ty);
            let m3 = a.mk_fvar(4, m3_ty);
            let wv = a.mk_fvar(5, w);
            let tr = a.mk_fvar(10, tr_ty);
            let c12 = a.mk_const(C_ITREE_REFINES, vec![s1, s2, q, p, r, w]);
            let ref12 = mk_app_many(a, c12, &[sig, h, m1, m2, wv]);
            let c23 = a.mk_const(C_ITREE_REFINES, vec![s2, s3, q, p, r, w]);
            let ref23 = mk_app_many(a, c23, &[sig, h, m2, m3, wv]);
            let ct1 = a.mk_const(C_ITREE_TRACE_OF, vec![s1, q, p, r, w]);
            let t1 = mk_app_many(a, ct1, &[sig, h, m1, wv, tr]);
            (s1, s2, s3, q, p, r, w, sig, h, m1, m2, m3, wv, tr_ty, tr, ref12, ref23, t1)
        };
        let u12 = use_itree_refines_unfold(cp, itree_refines_unfold, s1, s2, q, p, r, w, sig, h, m1, m2, wv)?;
        let u23 = use_itree_refines_unfold(cp, itree_refines_unfold, s2, s3, q, p, r, w, sig, h, m2, m3, wv)?;
        let u13 = use_itree_refines_unfold(cp, itree_refines_unfold, s1, s3, q, p, r, w, sig, h, m1, m3, wv)?;
        let a12 = cp.assume(ref12);
        let h12 = cp.eq_mp(u12, a12)?;
        let a23 = cp.assume(ref23);
        let h23 = cp.eq_mp(u23, a23)?;
        let imp12 = cp.forall_elim(l, h12, tr)?;
        let imp23 = cp.forall_elim(l, h23, tr)?;
        let h_t1 = cp.assume(t1);
        let h_t2 = cp.mp(l, imp12, h_t1)?;
        let h_t3 = cp.mp(l, imp23, h_t2)?;
        let imp13 = cp.disch(l, t1, h_t3)?;
        let fa13 = cp.forall_intro(l, 10, tr_ty, imp13)?;
        let g13 = cp.eq_mp_rev(u13, fa13)?;
        cp.disch_many(l, &[ref12, ref23], g13)
    })?;

    // 3. itree_refines_preserves_safety
    let itree_refines_preserves_safety = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s1, s2, q, p, r, w, sig, h, m1, m2, wv, pred, tr_ty, tr, ref12, safe2, t1) = {
            let a = cp.arena_mut();
            let s1 = a.ty_var(0);
            let s2 = a.ty_var(1);
            let q = a.ty_var(2);
            let p = a.ty_var(3);
            let r = a.ty_var(4);
            let w = a.ty_var(5);
            let b = a.ty_bool();
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let m1_ty = ty_itree(a, s1, q, p, r);
            let m2_ty = ty_itree(a, s2, q, p, r);
            let tr_ty = ty_trace(a, q, p, r);
            let pred_ty = a.ty_fun(tr_ty, b);
            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let m1 = a.mk_fvar(2, m1_ty);
            let m2 = a.mk_fvar(3, m2_ty);
            let wv = a.mk_fvar(4, w);
            let pred = a.mk_fvar(5, pred_ty);
            let tr = a.mk_fvar(10, tr_ty);
            let cr = a.mk_const(C_ITREE_REFINES, vec![s1, s2, q, p, r, w]);
            let ref12 = mk_app_many(a, cr, &[sig, h, m1, m2, wv]);
            let cs = a.mk_const(C_ITREE_SAFE, vec![s2, q, p, r, w]);
            let safe2 = mk_app_many(a, cs, &[sig, h, m2, wv, pred]);
            let ct = a.mk_const(C_ITREE_TRACE_OF, vec![s1, q, p, r, w]);
            let t1 = mk_app_many(a, ct, &[sig, h, m1, wv, tr]);
            (s1, s2, q, p, r, w, sig, h, m1, m2, wv, pred, tr_ty, tr, ref12, safe2, t1)
        };
        let u_ref = use_itree_refines_unfold(cp, itree_refines_unfold, s1, s2, q, p, r, w, sig, h, m1, m2, wv)?;
        let u_s2 = use_itree_safe_unfold(cp, itree_safe_unfold, s2, q, p, r, w, sig, h, m2, wv, pred)?;
        let u_s1 = use_itree_safe_unfold(cp, itree_safe_unfold, s1, q, p, r, w, sig, h, m1, wv, pred)?;
        let a_ref = cp.assume(ref12);
        let h_ref = cp.eq_mp(u_ref, a_ref)?;
        let a_s2 = cp.assume(safe2);
        let h_s2 = cp.eq_mp(u_s2, a_s2)?;
        let imp_r = cp.forall_elim(l, h_ref, tr)?;
        let imp_p = cp.forall_elim(l, h_s2, tr)?;
        let h_t1 = cp.assume(t1);
        let h_t2 = cp.mp(l, imp_r, h_t1)?;
        let h_p = cp.mp(l, imp_p, h_t2)?;
        let imp1 = cp.disch(l, t1, h_p)?;
        let fa1 = cp.forall_intro(l, 10, tr_ty, imp1)?;
        let g1 = cp.eq_mp_rev(u_s1, fa1)?;
        cp.disch_many(l, &[ref12, safe2], g1)
    })?;

    // 4. itree_exact_implies_quotient
    let itree_exact_implies_quotient = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s1, s2, q, p, r, w, sig, h, qrel, m1, m2, wv, tr_ty, tr, q_refl, ref12, t1) = {
            let a = cp.arena_mut();
            let s1 = a.ty_var(0);
            let s2 = a.ty_var(1);
            let q = a.ty_var(2);
            let p = a.ty_var(3);
            let r = a.ty_var(4);
            let w = a.ty_var(5);
            let b = a.ty_bool();
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let m1_ty = ty_itree(a, s1, q, p, r);
            let m2_ty = ty_itree(a, s2, q, p, r);
            let tr_ty = ty_trace(a, q, p, r);
            let qrel_ty = ty_fun_many(a, &[tr_ty, tr_ty], b);
            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let qrel = a.mk_fvar(2, qrel_ty);
            let m1 = a.mk_fvar(3, m1_ty);
            let m2 = a.mk_fvar(4, m2_ty);
            let wv = a.mk_fvar(5, w);
            let tr = a.mk_fvar(10, tr_ty);
            let qapp = mk_app2(a, qrel, tr, tr);
            let q_refl = mk_c_forall(a, 10, tr_ty, qapp);
            let cr = a.mk_const(C_ITREE_REFINES, vec![s1, s2, q, p, r, w]);
            let ref12 = mk_app_many(a, cr, &[sig, h, m1, m2, wv]);
            let ct = a.mk_const(C_ITREE_TRACE_OF, vec![s1, q, p, r, w]);
            let t1 = mk_app_many(a, ct, &[sig, h, m1, wv, tr]);
            (s1, s2, q, p, r, w, sig, h, qrel, m1, m2, wv, tr_ty, tr, q_refl, ref12, t1)
        };
        let u_ref = use_itree_refines_unfold(cp, itree_refines_unfold, s1, s2, q, p, r, w, sig, h, m1, m2, wv)?;
        let u_quot = {
            let concl = {
                let a = cp.arena_mut();
                let v0 = a.ty_var(0);
                let v1 = a.ty_var(1);
                let v2 = a.ty_var(2);
                let v3 = a.ty_var(3);
                let v4 = a.ty_var(4);
                let v5 = a.ty_var(5);
                let b = a.ty_bool();
                let sig_ty = ty_eff_sig(a, v2, v3);
                let h_ty = ty_handler(a, v5, v2, v3);
                let m1_ty = ty_itree(a, v0, v2, v3, v4);
                let m2_ty = ty_itree(a, v1, v2, v3, v4);
                let t_ty = ty_trace(a, v2, v3, v4);
                let qr_ty = ty_fun_many(a, &[t_ty, t_ty], b);
                let x0 = a.mk_fvar(0, sig_ty);
                let x1 = a.mk_fvar(1, h_ty);
                let x2 = a.mk_fvar(2, qr_ty);
                let x3 = a.mk_fvar(3, m1_ty);
                let x4 = a.mk_fvar(4, m2_ty);
                let x5 = a.mk_fvar(5, v5);
                let xt = a.mk_fvar(10, t_ty);
                let xts = a.mk_fvar(11, t_ty);
                let cq = a.mk_const(C_ITREE_QUOT_REFINES, vec![v0, v1, v2, v3, v4, v5]);
                let lhs = mk_app_many(a, cq, &[x0, x1, x2, x3, x4, x5]);
                let ca = a.mk_const(C_ITREE_TRACE_OF, vec![v0, v2, v3, v4, v5]);
                let ta = mk_app_many(a, ca, &[x0, x1, x3, x5, xt]);
                let cb = a.mk_const(C_ITREE_TRACE_OF, vec![v1, v2, v3, v4, v5]);
                let tb = mk_app_many(a, cb, &[x0, x1, x4, x5, xts]);
                let qapp = mk_app2(a, x2, xts, xt);
                let conj = mk_c_and(a, tb, qapp);
                let ex = mk_c_exists(a, 11, t_ty, conj);
                let imp = mk_c_imp(a, ta, ex);
                let rhs = mk_c_forall(a, 10, t_ty, imp);
                a.mk_eq_typed(b, lhs, rhs)
            };
            let b = cp.arena().ty_bool();
            let sig_ty = ty_eff_sig(cp.arena_mut(), q, p);
            let h_ty = ty_handler(cp.arena_mut(), w, q, p);
            let m1_ty = ty_itree(cp.arena_mut(), s1, q, p, r);
            let m2_ty = ty_itree(cp.arena_mut(), s2, q, p, r);
            let qr_ty = ty_fun_many(cp.arena_mut(), &[tr_ty, tr_ty], b);
            cp.use_lemma(
                itree_quot_refines_unfold,
                concl,
                vec![(0, s1), (1, s2), (2, q), (3, p), (4, r), (5, w)],
                vec![
                    (0, sig_ty, sig),
                    (1, h_ty, h),
                    (2, qr_ty, qrel),
                    (3, m1_ty, m1),
                    (4, m2_ty, m2),
                    (5, w, wv),
                ],
            )?
        };
        let h_qr = cp.assume(q_refl);
        let a_ref = cp.assume(ref12);
        let h_ref = cp.eq_mp(u_ref, a_ref)?;
        let imp_r = cp.forall_elim(l, h_ref, tr)?;
        let q_tr = cp.forall_elim(l, h_qr, tr)?;
        let h_t1 = cp.assume(t1);
        let h_t2 = cp.mp(l, imp_r, h_t1)?;
        let conj = cp.conj(l, h_t2, q_tr)?;
        let pred = {
            let a = cp.arena_mut();
            let tr_s = a.mk_fvar(11, tr_ty);
            let c2 = a.mk_const(C_ITREE_TRACE_OF, vec![s2, q, p, r, w]);
            let t2_s = mk_app_many(a, c2, &[sig, h, m2, wv, tr_s]);
            let qapp = mk_app2(a, qrel, tr_s, tr);
            let cnd = mk_c_and(a, t2_s, qapp);
            mk_lam(a, 11, tr_ty, cnd)
        };
        let ex = cp.exists_intro(l, tr_ty, pred, tr, conj)?;
        let imp = cp.disch(l, t1, ex)?;
        let fa = cp.forall_intro(l, 10, tr_ty, imp)?;
        let g = cp.eq_mp_rev(u_quot, fa)?;
        cp.disch_many(l, &[q_refl, ref12], g)
    })?;

    // 5. itree_refines_antisym_equiv
    let itree_refines_antisym_equiv = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s1, s2, q, p, r, w, sig, h, m1, m2, wv, tr_ty, tr, ref12, ref21, t1, t2) = {
            let a = cp.arena_mut();
            let s1 = a.ty_var(0);
            let s2 = a.ty_var(1);
            let q = a.ty_var(2);
            let p = a.ty_var(3);
            let r = a.ty_var(4);
            let w = a.ty_var(5);
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let m1_ty = ty_itree(a, s1, q, p, r);
            let m2_ty = ty_itree(a, s2, q, p, r);
            let tr_ty = ty_trace(a, q, p, r);
            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let m1 = a.mk_fvar(2, m1_ty);
            let m2 = a.mk_fvar(3, m2_ty);
            let wv = a.mk_fvar(4, w);
            let tr = a.mk_fvar(10, tr_ty);
            let c12 = a.mk_const(C_ITREE_REFINES, vec![s1, s2, q, p, r, w]);
            let ref12 = mk_app_many(a, c12, &[sig, h, m1, m2, wv]);
            let c21 = a.mk_const(C_ITREE_REFINES, vec![s2, s1, q, p, r, w]);
            let ref21 = mk_app_many(a, c21, &[sig, h, m2, m1, wv]);
            let ct1 = a.mk_const(C_ITREE_TRACE_OF, vec![s1, q, p, r, w]);
            let t1 = mk_app_many(a, ct1, &[sig, h, m1, wv, tr]);
            let ct2 = a.mk_const(C_ITREE_TRACE_OF, vec![s2, q, p, r, w]);
            let t2 = mk_app_many(a, ct2, &[sig, h, m2, wv, tr]);
            (s1, s2, q, p, r, w, sig, h, m1, m2, wv, tr_ty, tr, ref12, ref21, t1, t2)
        };
        let u12 = use_itree_refines_unfold(cp, itree_refines_unfold, s1, s2, q, p, r, w, sig, h, m1, m2, wv)?;
        let u21 = use_itree_refines_unfold(cp, itree_refines_unfold, s2, s1, q, p, r, w, sig, h, m2, m1, wv)?;
        let u_eq = {
            let concl = {
                let a = cp.arena_mut();
                let v0 = a.ty_var(0);
                let v1 = a.ty_var(1);
                let v2 = a.ty_var(2);
                let v3 = a.ty_var(3);
                let v4 = a.ty_var(4);
                let v5 = a.ty_var(5);
                let b = a.ty_bool();
                let sig_ty = ty_eff_sig(a, v2, v3);
                let h_ty = ty_handler(a, v5, v2, v3);
                let m1_ty = ty_itree(a, v0, v2, v3, v4);
                let m2_ty = ty_itree(a, v1, v2, v3, v4);
                let t_ty = ty_trace(a, v2, v3, v4);
                let x0 = a.mk_fvar(0, sig_ty);
                let x1 = a.mk_fvar(1, h_ty);
                let x2 = a.mk_fvar(2, m1_ty);
                let x3 = a.mk_fvar(3, m2_ty);
                let x4 = a.mk_fvar(4, v5);
                let xt = a.mk_fvar(10, t_ty);
                let ce = a.mk_const(C_ITREE_TRACE_EQUIV, vec![v0, v1, v2, v3, v4, v5]);
                let lhs = mk_app_many(a, ce, &[x0, x1, x2, x3, x4]);
                let ca = a.mk_const(C_ITREE_TRACE_OF, vec![v0, v2, v3, v4, v5]);
                let ta = mk_app_many(a, ca, &[x0, x1, x2, x4, xt]);
                let cb = a.mk_const(C_ITREE_TRACE_OF, vec![v1, v2, v3, v4, v5]);
                let tb = mk_app_many(a, cb, &[x0, x1, x3, x4, xt]);
                let eq = a.mk_eq_typed(b, ta, tb);
                let rhs = mk_c_forall(a, 10, t_ty, eq);
                a.mk_eq_typed(b, lhs, rhs)
            };
            let sig_ty = ty_eff_sig(cp.arena_mut(), q, p);
            let h_ty = ty_handler(cp.arena_mut(), w, q, p);
            let m1_ty = ty_itree(cp.arena_mut(), s1, q, p, r);
            let m2_ty = ty_itree(cp.arena_mut(), s2, q, p, r);
            cp.use_lemma(
                itree_trace_equiv_unfold,
                concl,
                vec![(0, s1), (1, s2), (2, q), (3, p), (4, r), (5, w)],
                vec![
                    (0, sig_ty, sig),
                    (1, h_ty, h),
                    (2, m1_ty, m1),
                    (3, m2_ty, m2),
                    (4, w, wv),
                ],
            )?
        };
        let a12 = cp.assume(ref12);
        let h12 = cp.eq_mp(u12, a12)?;
        let a21 = cp.assume(ref21);
        let h21 = cp.eq_mp(u21, a21)?;
        let imp12 = cp.forall_elim(l, h12, tr)?;
        let imp21 = cp.forall_elim(l, h21, tr)?;
        let a_t1 = cp.assume(t1);
        let d_t2 = cp.mp(l, imp12, a_t1)?;
        let a_t2 = cp.assume(t2);
        let d_t1 = cp.mp(l, imp21, a_t2)?;
        let eq_t = cp.deduct(d_t1, d_t2);
        let fa = cp.forall_intro(l, 10, tr_ty, eq_t)?;
        let g = cp.eq_mp_rev(u_eq, fa)?;
        cp.disch_many(l, &[ref12, ref21], g)
    })?;

    Ok((
        itree_refines_refl,
        itree_refines_trans,
        itree_refines_preserves_safety,
        itree_exact_implies_quotient,
        itree_refines_antisym_equiv,
    ))
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn admit_step_res_map_and_itree_proj_lemmas(
    core: &mut Core,
    pc: &ProofCombinatorHashes,
    step_res_map_state_unfold: Hash,
    step_res_case_ret: Hash,
    step_res_case_req: Hash,
    step_res_case_tau: Hash,
    step_res_case_fault: Hash,
    mk_itree_unfold: Hash,
    itree_init_unfold: Hash,
    itree_recover_unfold: Hash,
    itree_step_unfold: Hash,
) -> Result<(Hash, Hash, Hash, Hash, Hash, Hash, Hash), CombError> {
    let l: &LogicHashes = &pc.na.nl.logic;

    let unfold_map = |cp: &mut CombProof<'_>,
                      ts1: TypeId,
                      treq: TypeId,
                      tret: TypeId,
                      ts2: TypeId,
                      f: TermId,
                      sr: TermId|
     -> Result<Step, CombError> {
        let concl = {
            let a = cp.arena_mut();
            let v0 = a.ty_var(0);
            let v1 = a.ty_var(1);
            let v2 = a.ty_var(2);
            let v3 = a.ty_var(3);
            let tres1 = ty_step_res(a, v0, v1, v2);
            let tres2 = ty_step_res(a, v3, v1, v2);
            let f_ty = a.ty_fun(v0, v3);
            let vf = a.mk_fvar(0, f_ty);
            let vsr = a.mk_fvar(1, tres1);
            let cm = a.mk_const(C_STEP_RES_MAP_STATE, vec![v0, v1, v2, v3]);
            let lhs = mk_app2(a, cm, vf, vsr);
            let c_case = a.mk_const(C_STEP_RES_CASE, vec![v0, v1, v2, tres2]);
            let c_ret2 = a.mk_const(C_STEP_RET, vec![v3, v1, v2]);
            let c_req2 = a.mk_const(C_STEP_REQ, vec![v3, v1, v2]);
            let c_tau2 = a.mk_const(C_STEP_TAU, vec![v3, v1, v2]);
            let c_fault2 = a.mk_const(C_STEP_FAULT, vec![v3, v1, v2]);
            let s1_v = a.mk_fvar(10, v0);
            let q_v = a.mk_fvar(11, v1);
            let f_s1 = a.mk_app(vf, s1_v);
            let req_b = mk_app2(a, c_req2, f_s1, q_v);
            let on_req = mk_lam_many(a, &[(10, v0), (11, v1)], req_b);
            let tau_b = a.mk_app(c_tau2, f_s1);
            let on_tau = mk_lam(a, 10, v0, tau_b);
            let rhs = mk_app_many(a, c_case, &[vsr, c_ret2, on_req, on_tau, c_fault2]);
            a.mk_eq_typed(tres2, lhs, rhs)
        };
        let tres1 = ty_step_res(cp.arena_mut(), ts1, treq, tret);
        let f_ty = cp.arena_mut().ty_fun(ts1, ts2);
        cp.use_lemma(
            step_res_map_state_unfold,
            concl,
            vec![(0, ts1), (1, treq), (2, tret), (3, ts2)],
            vec![(0, f_ty, f), (1, tres1, sr)],
        )
    };

    let build_map_branches = |a: &mut HolArena,
                              ts1: TypeId,
                              treq: TypeId,
                              tret: TypeId,
                              ts2: TypeId,
                              f: TermId|
     -> (TermId, TermId, TermId, TermId) {
        let c_ret2 = a.mk_const(C_STEP_RET, vec![ts2, treq, tret]);
        let c_req2 = a.mk_const(C_STEP_REQ, vec![ts2, treq, tret]);
        let c_tau2 = a.mk_const(C_STEP_TAU, vec![ts2, treq, tret]);
        let c_fault2 = a.mk_const(C_STEP_FAULT, vec![ts2, treq, tret]);
        let s1_v = a.mk_fvar(10, ts1);
        let q_v = a.mk_fvar(11, treq);
        let f_s1 = a.mk_app(f, s1_v);
        let req_b = mk_app2(a, c_req2, f_s1, q_v);
        let on_req = mk_lam_many(a, &[(10, ts1), (11, treq)], req_b);
        let tau_b = a.mk_app(c_tau2, f_s1);
        let on_tau = mk_lam(a, 10, ts1, tau_b);
        (c_ret2, on_req, on_tau, c_fault2)
    };

    // 1. step_res_map_state_ret
    let step_res_map_state_ret = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (ts1, treq, tret, ts2, tres2, f, r, sr, c_ret2, on_req, on_tau, c_fault2) = {
            let a = cp.arena_mut();
            let ts1 = a.ty_var(0);
            let treq = a.ty_var(1);
            let tret = a.ty_var(2);
            let ts2 = a.ty_var(3);
            let tres2 = ty_step_res(a, ts2, treq, tret);
            let f_t = a.ty_fun(ts1, ts2);
            let f = a.mk_fvar(0, f_t);
            let r = a.mk_fvar(1, tret);
            let c_ret1 = a.mk_const(C_STEP_RET, vec![ts1, treq, tret]);
            let sr = a.mk_app(c_ret1, r);
            let (c_ret2, on_req, on_tau, c_fault2) = build_map_branches(a, ts1, treq, tret, ts2, f);
            (ts1, treq, tret, ts2, tres2, f, r, sr, c_ret2, on_req, on_tau, c_fault2)
        };
        let u = unfold_map(cp, ts1, treq, tret, ts2, f, sr)?;
        let c_step = use_step_res_case_ret(
            cp,
            step_res_case_ret,
            ts1,
            treq,
            tret,
            tres2,
            r,
            c_ret2,
            on_req,
            on_tau,
            c_fault2,
        )?;
        cp.trans(u, c_step)
    })?;

    // 2. step_res_map_state_req
    let step_res_map_state_req = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (ts1, treq, tret, ts2, tres2, f, s, q, sr, c_ret2, on_req, on_tau, c_fault2) = {
            let a = cp.arena_mut();
            let ts1 = a.ty_var(0);
            let treq = a.ty_var(1);
            let tret = a.ty_var(2);
            let ts2 = a.ty_var(3);
            let tres2 = ty_step_res(a, ts2, treq, tret);
            let f_t = a.ty_fun(ts1, ts2);
            let f = a.mk_fvar(0, f_t);
            let s = a.mk_fvar(1, ts1);
            let q = a.mk_fvar(2, treq);
            let c_req1 = a.mk_const(C_STEP_REQ, vec![ts1, treq, tret]);
            let sr = mk_app2(a, c_req1, s, q);
            let (c_ret2, on_req, on_tau, c_fault2) = build_map_branches(a, ts1, treq, tret, ts2, f);
            (ts1, treq, tret, ts2, tres2, f, s, q, sr, c_ret2, on_req, on_tau, c_fault2)
        };
        let u = unfold_map(cp, ts1, treq, tret, ts2, f, sr)?;
        let c_step = use_step_res_case_req(
            cp,
            step_res_case_req,
            ts1,
            treq,
            tret,
            tres2,
            s,
            q,
            c_ret2,
            on_req,
            on_tau,
            c_fault2,
        )?;
        let b_step = cp.beta_reduce_n(on_req, &[s, q])?;
        cp.trans_chain(&[u, c_step, b_step])
    })?;

    // 3. step_res_map_state_tau
    let step_res_map_state_tau = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (ts1, treq, tret, ts2, tres2, f, s, sr, c_ret2, on_req, on_tau, c_fault2) = {
            let a = cp.arena_mut();
            let ts1 = a.ty_var(0);
            let treq = a.ty_var(1);
            let tret = a.ty_var(2);
            let ts2 = a.ty_var(3);
            let tres2 = ty_step_res(a, ts2, treq, tret);
            let f_t = a.ty_fun(ts1, ts2);
            let f = a.mk_fvar(0, f_t);
            let s = a.mk_fvar(1, ts1);
            let c_tau1 = a.mk_const(C_STEP_TAU, vec![ts1, treq, tret]);
            let sr = a.mk_app(c_tau1, s);
            let (c_ret2, on_req, on_tau, c_fault2) = build_map_branches(a, ts1, treq, tret, ts2, f);
            (ts1, treq, tret, ts2, tres2, f, s, sr, c_ret2, on_req, on_tau, c_fault2)
        };
        let u = unfold_map(cp, ts1, treq, tret, ts2, f, sr)?;
        let c_step = use_step_res_case_tau(
            cp,
            step_res_case_tau,
            ts1,
            treq,
            tret,
            tres2,
            s,
            c_ret2,
            on_req,
            on_tau,
            c_fault2,
        )?;
        let b_step = cp.beta(on_tau, s)?;
        cp.trans_chain(&[u, c_step, b_step])
    })?;

    // 4. step_res_map_state_fault
    let step_res_map_state_fault = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (ts1, treq, tret, ts2, tres2, f, ev, sr, c_ret2, on_req, on_tau, c_fault2) = {
            let a = cp.arena_mut();
            let ts1 = a.ty_var(0);
            let treq = a.ty_var(1);
            let tret = a.ty_var(2);
            let ts2 = a.ty_var(3);
            let fe = ty_fail_event(a);
            let tres2 = ty_step_res(a, ts2, treq, tret);
            let f_t = a.ty_fun(ts1, ts2);
            let f = a.mk_fvar(0, f_t);
            let ev = a.mk_fvar(1, fe);
            let c_flt1 = a.mk_const(C_STEP_FAULT, vec![ts1, treq, tret]);
            let sr = a.mk_app(c_flt1, ev);
            let (c_ret2, on_req, on_tau, c_fault2) = build_map_branches(a, ts1, treq, tret, ts2, f);
            (ts1, treq, tret, ts2, tres2, f, ev, sr, c_ret2, on_req, on_tau, c_fault2)
        };
        let u = unfold_map(cp, ts1, treq, tret, ts2, f, sr)?;
        let c_step = use_step_res_case_fault(
            cp,
            step_res_case_fault,
            ts1,
            treq,
            tret,
            tres2,
            ev,
            c_ret2,
            on_req,
            on_tau,
            c_fault2,
        )?;
        cp.trans(u, c_step)
    })?;

    // 5..7. itree_init_mk, itree_recover_mk, itree_step_mk
    let build_itree_mk_ctx = |a: &mut HolArena| {
        let s = a.ty_var(0);
        let q = a.ty_var(1);
        let p = a.ty_var(2);
        let r = a.ty_var(3);
        let rec_ty = a.ty_fun(s, s);
        let opt_p = ty_option(a, p);
        let sres = ty_step_res(a, s, q, r);
        let step_ty = ty_fun_many(a, &[s, opt_p], sres);
        let inner_ty = ty_pair(a, rec_ty, step_ty);
        let mt = ty_pair(a, s, inner_ty);
        let init_v = a.mk_fvar(0, s);
        let rec_v = a.mk_fvar(1, rec_ty);
        let step_v = a.mk_fvar(2, step_ty);
        let c_mk = a.mk_const(C_MK_ITREE, vec![s, q, p, r]);
        let m_tm = mk_app3(a, c_mk, init_v, rec_v, step_v);
        let inner_p = mk_pair(a, rec_ty, step_ty, rec_v, step_v);
        (s, q, p, r, rec_ty, step_ty, inner_ty, mt, init_v, rec_v, step_v, m_tm, inner_p)
    };

    let itree_init_mk = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s, q, p, r, rec_ty, step_ty, inner_ty, mt, init_v, rec_v, step_v, m_tm, inner_p) =
            build_itree_mk_ctx(cp.arena_mut());
        let u_init = {
            let concl = {
                let a = cp.arena_mut();
                let x = a.mk_fvar(0, mt);
                let c = a.mk_const(C_ITREE_INIT, vec![s, q, p, r]);
                let lhs = a.mk_app(c, x);
                let rhs = mk_fst(a, s, inner_ty, x);
                a.mk_eq_typed(s, lhs, rhs)
            };
            cp.use_lemma(itree_init_unfold, concl, vec![], vec![(0, mt, m_tm)])?
        };
        let u_mk = {
            let concl = {
                let a = cp.arena_mut();
                let x0 = a.mk_fvar(0, s);
                let x1 = a.mk_fvar(1, rec_ty);
                let x2 = a.mk_fvar(2, step_ty);
                let c = a.mk_const(C_MK_ITREE, vec![s, q, p, r]);
                let lhs = mk_app3(a, c, x0, x1, x2);
                let ip = mk_pair(a, rec_ty, step_ty, x1, x2);
                let rhs = mk_pair(a, s, inner_ty, x0, ip);
                a.mk_eq_typed(mt, lhs, rhs)
            };
            cp.use_lemma(
                mk_itree_unfold,
                concl,
                vec![],
                vec![(0, s, init_v), (1, rec_ty, rec_v), (2, step_ty, step_v)],
            )?
        };
        let c_fst = cp.arena_mut().mk_const(crate::logic::C_FST, vec![s, inner_ty]);
        let s2 = cp.app_eq(c_fst, u_mk)?;
        let s3 = cp.fst_pair(l, s, inner_ty, init_v, inner_p)?;
        cp.trans_chain(&[u_init, s2, s3])
    })?;

    let itree_recover_mk = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s, q, p, r, rec_ty, step_ty, inner_ty, mt, init_v, rec_v, step_v, m_tm, inner_p) =
            build_itree_mk_ctx(cp.arena_mut());
        let u_rec = {
            let concl = {
                let a = cp.arena_mut();
                let x = a.mk_fvar(0, mt);
                let c = a.mk_const(C_ITREE_RECOVER, vec![s, q, p, r]);
                let lhs = a.mk_app(c, x);
                let sn = mk_snd(a, s, inner_ty, x);
                let rhs = mk_fst(a, rec_ty, step_ty, sn);
                a.mk_eq_typed(rec_ty, lhs, rhs)
            };
            cp.use_lemma(itree_recover_unfold, concl, vec![], vec![(0, mt, m_tm)])?
        };
        let u_mk = {
            let concl = {
                let a = cp.arena_mut();
                let x0 = a.mk_fvar(0, s);
                let x1 = a.mk_fvar(1, rec_ty);
                let x2 = a.mk_fvar(2, step_ty);
                let c = a.mk_const(C_MK_ITREE, vec![s, q, p, r]);
                let lhs = mk_app3(a, c, x0, x1, x2);
                let ip = mk_pair(a, rec_ty, step_ty, x1, x2);
                let rhs = mk_pair(a, s, inner_ty, x0, ip);
                a.mk_eq_typed(mt, lhs, rhs)
            };
            cp.use_lemma(
                mk_itree_unfold,
                concl,
                vec![],
                vec![(0, s, init_v), (1, rec_ty, rec_v), (2, step_ty, step_v)],
            )?
        };
        let c_snd = cp.arena_mut().mk_const(crate::logic::C_SND, vec![s, inner_ty]);
        let c_fst = cp.arena_mut().mk_const(crate::logic::C_FST, vec![rec_ty, step_ty]);
        let a_snd = cp.app_eq(c_snd, u_mk)?;
        let s2 = cp.app_eq(c_fst, a_snd)?;
        let sp = cp.snd_pair(l, s, inner_ty, init_v, inner_p)?;
        let s3 = cp.app_eq(c_fst, sp)?;
        let s4 = cp.fst_pair(l, rec_ty, step_ty, rec_v, step_v)?;
        cp.trans_chain(&[u_rec, s2, s3, s4])
    })?;

    let itree_step_mk = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s, q, p, r, rec_ty, step_ty, inner_ty, mt, init_v, rec_v, step_v, m_tm, inner_p) =
            build_itree_mk_ctx(cp.arena_mut());
        let u_st = {
            let concl = {
                let a = cp.arena_mut();
                let x = a.mk_fvar(0, mt);
                let c = a.mk_const(C_ITREE_STEP, vec![s, q, p, r]);
                let lhs = a.mk_app(c, x);
                let sn = mk_snd(a, s, inner_ty, x);
                let rhs = mk_snd(a, rec_ty, step_ty, sn);
                a.mk_eq_typed(step_ty, lhs, rhs)
            };
            cp.use_lemma(itree_step_unfold, concl, vec![], vec![(0, mt, m_tm)])?
        };
        let u_mk = {
            let concl = {
                let a = cp.arena_mut();
                let x0 = a.mk_fvar(0, s);
                let x1 = a.mk_fvar(1, rec_ty);
                let x2 = a.mk_fvar(2, step_ty);
                let c = a.mk_const(C_MK_ITREE, vec![s, q, p, r]);
                let lhs = mk_app3(a, c, x0, x1, x2);
                let ip = mk_pair(a, rec_ty, step_ty, x1, x2);
                let rhs = mk_pair(a, s, inner_ty, x0, ip);
                a.mk_eq_typed(mt, lhs, rhs)
            };
            cp.use_lemma(
                mk_itree_unfold,
                concl,
                vec![],
                vec![(0, s, init_v), (1, rec_ty, rec_v), (2, step_ty, step_v)],
            )?
        };
        let c_snd1 = cp.arena_mut().mk_const(crate::logic::C_SND, vec![s, inner_ty]);
        let c_snd2 = cp.arena_mut().mk_const(crate::logic::C_SND, vec![rec_ty, step_ty]);
        let a_snd = cp.app_eq(c_snd1, u_mk)?;
        let s2 = cp.app_eq(c_snd2, a_snd)?;
        let sp = cp.snd_pair(l, s, inner_ty, init_v, inner_p)?;
        let s3 = cp.app_eq(c_snd2, sp)?;
        let s4 = cp.snd_pair(l, rec_ty, step_ty, rec_v, step_v)?;
        cp.trans_chain(&[u_st, s2, s3, s4])
    })?;

    Ok((
        step_res_map_state_ret,
        step_res_map_state_req,
        step_res_map_state_tau,
        step_res_map_state_fault,
        itree_init_mk,
        itree_recover_mk,
        itree_step_mk,
    ))
}

#[allow(clippy::too_many_arguments)]
fn build_exec_step_body(
    a: &mut HolArena,
    s: TypeId,
    q: TypeId,
    p: TypeId,
    r: TypeId,
    w: TypeId,
    sig: TermId,
    h: TermId,
    m: TermId,
    rec: TermId,
    s1: TermId,
    p1: TermId,
    w1: TermId,
    tr1: TermId,
    s1_out: TermId,
    w1_out: TermId,
) -> TermId {
    let b = a.ty_bool();
    let b8 = ty_bv8(a);
    let opt_p = ty_option(a, p);
    let ev_ty = ty_trace_event(a, q, p, r);
    let tr_ty = ty_list(a, ev_ty);
    let fe = ty_fail_event(a);
    let nil_tr = mk_nil(a, ev_ty);

    let c_mstep = a.mk_const(C_ITREE_STEP, vec![s, q, p, r]);
    let m_step = a.mk_app(c_mstep, m);
    let c_mrec = a.mk_const(C_ITREE_RECOVER, vec![s, q, p, r]);
    let m_recover = a.mk_app(c_mrec, m);
    let cur_sr = mk_app2(a, m_step, s1, p1);
    let c_case_b = a.mk_const(C_STEP_RES_CASE, vec![s, q, r, b]);

    let eq_s1 = a.mk_eq_typed(s, s1_out, s1);
    let eq_w1 = a.mk_eq_typed(w, w1_out, w1);
    let eq_sw1 = mk_c_and(a, eq_s1, eq_w1);

    let rv = a.mk_fvar(40, r);
    let c_ev_ret = a.mk_const(C_EV_RETURN, vec![q, p, r]);
    let ev_ret = a.mk_app(c_ev_ret, rv);
    let ret_tr = mk_cons(a, ev_ty, ev_ret, nil_tr);
    let eq_ret_tr = a.mk_eq_typed(tr_ty, tr1, ret_tr);
    let cl_ret_b = mk_c_and(a, eq_ret_tr, eq_sw1);
    let cl_ret = mk_lam(a, 40, r, cl_ret_b);

    let sn = a.mk_fvar(41, s);
    let req_v = a.mk_fvar(42, q);
    let rep_v = a.mk_fvar(43, p);
    let wn = a.mk_fvar(44, w);
    let tr_tail = a.mk_fvar(45, tr_ty);
    let fev = a.mk_fvar(46, fe);

    let c_vreq = a.mk_const(C_SIG_VALID_REQ, vec![q, p]);
    let sig_vreq = a.mk_app(c_vreq, sig);
    let c_vrep = a.mk_const(C_SIG_VALID_REPLY, vec![q, p]);
    let sig_vrep = a.mk_app(c_vrep, sig);
    let c_tag = a.mk_const(C_SIG_TAG_OF, vec![q, p]);
    let sig_tag = a.mk_app(c_tag, sig);
    let c_hs = a.mk_const(C_HANDLER_STEP, vec![w, q, p]);
    let h_step = a.mk_app(c_hs, h);
    let c_hc = a.mk_const(C_HANDLER_CRASH, vec![w, q, p]);
    let h_crash = a.mk_app(c_hc, h);

    let vreq_ok = a.mk_app(sig_vreq, req_v);
    let vrep_ok = mk_app2(a, sig_vrep, req_v, rep_v);
    let hstep_ok = mk_app_many(a, h_step, &[w1, req_v, rep_v, wn]);
    let c_ev_io = a.mk_const(C_EV_IO, vec![q, p, r]);
    let ev_io = mk_app2(a, c_ev_io, req_v, rep_v);
    let some_rep = mk_some(a, p, rep_v);
    let rec_io = mk_app_many(a, rec, &[sn, some_rep, wn, tr_tail, s1_out, w1_out]);
    let io_tr = mk_cons(a, ev_ty, ev_io, tr_tail);
    let eq_io_tr = a.mk_eq_typed(tr_ty, tr1, io_tr);
    let io_and = mk_c_and(a, eq_io_tr, rec_io);
    let io_ex = mk_c_exists(a, 45, tr_ty, io_and);
    let ok_branch = mk_c_and(a, vrep_ok, io_ex);

    let dom_tag = a.mk_const(C_FAIL_TRACE_DOMAIN_TAG, Vec::new());
    let c_ev_fc = a.mk_const(C_EV_FAIL_CLOSED, vec![q, p, r]);
    let ev_fc = mk_app2(a, c_ev_fc, fev, dom_tag);
    let c_fev_tag = a.mk_const(C_FAIL_REQ_TAG, Vec::new());
    let fev_tag = a.mk_app(c_fev_tag, fev);
    let req_tag = a.mk_app(sig_tag, req_v);
    let fc_tr = mk_cons(a, ev_ty, ev_fc, nil_tr);
    let eq_fc_tr = a.mk_eq_typed(tr_ty, tr1, fc_tr);
    let eq_fc_tag = a.mk_eq_typed(b8, fev_tag, req_tag);
    let fc_in = mk_c_and(a, eq_fc_tag, eq_sw1);
    let fc_all = mk_c_and(a, eq_fc_tr, fc_in);
    let fc_ex = mk_c_exists(a, 46, fe, fc_all);
    let not_vrep = mk_c_not(a, vrep_ok);
    let fc_branch = mk_c_and(a, not_vrep, fc_ex);

    let ok_or_fc = mk_c_or(a, ok_branch, fc_branch);
    let h_and_res = mk_c_and(a, hstep_ok, ok_or_fc);
    let ex_wn = mk_c_exists(a, 44, w, h_and_res);
    let ex_rep = mk_c_exists(a, 43, p, ex_wn);
    let cl_req_b = mk_c_and(a, vreq_ok, ex_rep);
    let cl_req = mk_lam_many(a, &[(41, s), (42, q)], cl_req_b);

    let none_p = mk_none(a, p);
    let tau_rec = mk_app_many(a, rec, &[sn, none_p, w1, tr1, s1_out, w1_out]);
    let cl_tau = mk_lam(a, 41, s, tau_rec);

    let fev2 = a.mk_fvar(47, fe);
    let ev_fc2 = mk_app2(a, c_ev_fc, fev2, dom_tag);
    let fc2_tr = mk_cons(a, ev_ty, ev_fc2, nil_tr);
    let eq_fc2_tr = a.mk_eq_typed(tr_ty, tr1, fc2_tr);
    let cl_flt_b = mk_c_and(a, eq_fc2_tr, eq_sw1);
    let cl_fault = mk_lam(a, 47, fe, cl_flt_b);

    let step_dispatch = mk_app_many(a, c_case_b, &[cur_sr, cl_ret, cl_req, cl_tau, cl_fault]);

    let wc = a.mk_fvar(48, w);
    let tr_c = a.mk_fvar(49, tr_ty);
    let ev_cr = a.mk_const(C_EV_CRASH, vec![q, p, r]);
    let rec_s1 = a.mk_app(m_recover, s1);
    let crash_rec = mk_app_many(a, rec, &[rec_s1, none_p, wc, tr_c, s1_out, w1_out]);
    let hcrash_ok = mk_app2(a, h_crash, w1, wc);
    let cr_tr = mk_cons(a, ev_ty, ev_cr, tr_c);
    let eq_cr_tr = a.mk_eq_typed(tr_ty, tr1, cr_tr);
    let cr_in = mk_c_and(a, eq_cr_tr, crash_rec);
    let cr_all = mk_c_and(a, hcrash_ok, cr_in);
    let ex_trc = mk_c_exists(a, 49, tr_ty, cr_all);
    let ex_wc = mk_c_exists(a, 48, w, ex_trc);
    let eq_p1_none = a.mk_eq_typed(opt_p, p1, none_p);
    let cl_crash = mk_c_and(a, eq_p1_none, ex_wc);

    mk_c_or(a, step_dispatch, cl_crash)
}

#[allow(clippy::too_many_arguments)]
fn build_exec_rec_parts(
    a: &mut HolArena,
    s: TypeId,
    q: TypeId,
    p: TypeId,
    r: TypeId,
    w: TypeId,
    sig: TermId,
    h: TermId,
    m: TermId,
) -> (TypeId, TermId, TermId) {
    let b = a.ty_bool();
    let nat = ty_nat(a);
    let opt_p = ty_option(a, p);
    let ev_ty = ty_trace_event(a, q, p, r);
    let tr_ty = ty_list(a, ev_ty);
    let rel_ty = ty_fun_many(a, &[s, opt_p, w, tr_ty, s, w], b);

    let s0 = a.mk_fvar(20, s);
    let w0 = a.mk_fvar(22, w);
    let tr0 = a.mk_fvar(23, tr_ty);
    let s0_out = a.mk_fvar(24, s);
    let w0_out = a.mk_fvar(25, w);
    let nil_tr = mk_nil(a, ev_ty);
    let eq_tr0 = a.mk_eq_typed(tr_ty, tr0, nil_tr);
    let eq_s0 = a.mk_eq_typed(s, s0_out, s0);
    let eq_w0 = a.mk_eq_typed(w, w0_out, w0);
    let eq_sw0 = mk_c_and(a, eq_s0, eq_w0);
    let base_body = mk_c_and(a, eq_tr0, eq_sw0);
    let base_rel = mk_lam_many(
        a,
        &[(20, s), (21, opt_p), (22, w), (23, tr_ty), (24, s), (25, w)],
        base_body,
    );

    let rec = a.mk_fvar(31, rel_ty);
    let s1 = a.mk_fvar(32, s);
    let p1 = a.mk_fvar(33, opt_p);
    let w1 = a.mk_fvar(34, w);
    let tr1 = a.mk_fvar(35, tr_ty);
    let s1_out = a.mk_fvar(36, s);
    let w1_out = a.mk_fvar(37, w);
    let body = build_exec_step_body(a, s, q, p, r, w, sig, h, m, rec, s1, p1, w1, tr1, s1_out, w1_out);
    let step_rel = mk_lam_many(
        a,
        &[
            (30, nat),
            (31, rel_ty),
            (32, s),
            (33, opt_p),
            (34, w),
            (35, tr_ty),
            (36, s),
            (37, w),
        ],
        body,
    );

    (rel_ty, base_rel, step_rel)
}

fn admit_itree_exec_step_lemmas(
    core: &mut Core,
    pc: &ProofCombinatorHashes,
    itree_exec_unfold: Hash,
) -> Result<(Hash, Hash), CombError> {
    let na = &pc.na;

    let build_exec_unfold_concl = |a: &mut HolArena| -> TermId {
        let s = a.ty_var(0);
        let q = a.ty_var(1);
        let p = a.ty_var(2);
        let r = a.ty_var(3);
        let w = a.ty_var(4);
        let b = a.ty_bool();
        let nat = ty_nat(a);
        let opt_p = ty_option(a, p);
        let tr_ty = ty_trace(a, q, p, r);
        let sig_ty = ty_eff_sig(a, q, p);
        let h_ty = ty_handler(a, w, q, p);
        let m_ty = ty_itree(a, s, q, p, r);
        let x0 = a.mk_fvar(0, sig_ty);
        let x1 = a.mk_fvar(1, h_ty);
        let x2 = a.mk_fvar(2, m_ty);
        let x3 = a.mk_fvar(3, nat);
        let x4 = a.mk_fvar(4, s);
        let x5 = a.mk_fvar(5, opt_p);
        let x6 = a.mk_fvar(6, w);
        let x7 = a.mk_fvar(7, tr_ty);
        let x8 = a.mk_fvar(8, s);
        let x9 = a.mk_fvar(9, w);
        let (rt, br, sr) = build_exec_rec_parts(a, s, q, p, r, w, x0, x1, x2);
        let c_ex = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w]);
        let lhs = mk_app_many(a, c_ex, &[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]);
        let nr = mk_nat_rec(a, rt, br, sr, x3);
        let rhs = mk_app_many(a, nr, &[x4, x5, x6, x7, x8, x9]);
        a.mk_eq_typed(b, lhs, rhs)
    };

    // 1. itree_exec_zero
    let itree_exec_zero = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s, q, p, r, w, st, prep, wv, tr, s_out, w_out, rel_ty, base_rel, step_rel) = {
            let a = cp.arena_mut();
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let w = a.ty_var(4);
            let opt_p = ty_option(a, p);
            let tr_ty = ty_trace(a, q, p, r);
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let m_ty = ty_itree(a, s, q, p, r);
            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let m = a.mk_fvar(2, m_ty);
            let st = a.mk_fvar(4, s);
            let prep = a.mk_fvar(5, opt_p);
            let wv = a.mk_fvar(6, w);
            let tr = a.mk_fvar(7, tr_ty);
            let s_out = a.mk_fvar(8, s);
            let w_out = a.mk_fvar(9, w);
            let (rel_ty, base_rel, step_rel) = build_exec_rec_parts(a, s, q, p, r, w, sig, h, m);
            (s, q, p, r, w, st, prep, wv, tr, s_out, w_out, rel_ty, base_rel, step_rel)
        };
        let _ = (s, q, p, r, w);
        let concl = build_exec_unfold_concl(cp.arena_mut());
        let nat = ty_nat(cp.arena_mut());
        let z = mk_nat_zero(cp.arena_mut());
        let u_exec = cp.use_lemma(itree_exec_unfold, concl, vec![], vec![(3, nat, z)])?;
        let nr0 = cp.nat_rec_zero(na, rel_ty, base_rel, step_rel)?;
        let mut app_eq = nr0;
        for &arg in &[st, prep, wv, tr, s_out, w_out] {
            let r_arg = cp.refl(arg)?;
            app_eq = cp.mk_comb(app_eq, r_arg)?;
        }
        let beta_s = cp.beta_reduce_n(base_rel, &[st, prep, wv, tr, s_out, w_out])?;
        cp.trans_chain(&[u_exec, app_eq, beta_s])
    })?;

    // 2. itree_exec_suc
    let itree_exec_suc = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s, q, p, r, w, sig, h, m, fuel, st, prep, wv, tr, s_out, w_out, rel_ty, base_rel, step_rel, opt_p, tr_ty, b) = {
            let a = cp.arena_mut();
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let w = a.ty_var(4);
            let b = a.ty_bool();
            let nat = ty_nat(a);
            let opt_p = ty_option(a, p);
            let tr_ty = ty_trace(a, q, p, r);
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let m_ty = ty_itree(a, s, q, p, r);
            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let m = a.mk_fvar(2, m_ty);
            let fuel = a.mk_fvar(3, nat);
            let st = a.mk_fvar(4, s);
            let prep = a.mk_fvar(5, opt_p);
            let wv = a.mk_fvar(6, w);
            let tr = a.mk_fvar(7, tr_ty);
            let s_out = a.mk_fvar(8, s);
            let w_out = a.mk_fvar(9, w);
            let (rel_ty, base_rel, step_rel) = build_exec_rec_parts(a, s, q, p, r, w, sig, h, m);
            (s, q, p, r, w, sig, h, m, fuel, st, prep, wv, tr, s_out, w_out, rel_ty, base_rel, step_rel, opt_p, tr_ty, b)
        };
        let nat = ty_nat(cp.arena_mut());
        let sfuel = mk_nat_suc(cp.arena_mut(), fuel);
        let c1 = build_exec_unfold_concl(cp.arena_mut());
        let u_suc = cp.use_lemma(itree_exec_unfold, c1, vec![], vec![(3, nat, sfuel)])?;
        let nr_suc = cp.nat_rec_suc(na, rel_ty, base_rel, step_rel, fuel)?;
        let mut app_eq = nr_suc;
        for &arg in &[st, prep, wv, tr, s_out, w_out] {
            let r_arg = cp.refl(arg)?;
            app_eq = cp.mk_comb(app_eq, r_arg)?;
        }
        // Prove `nat_rec rel_ty base_rel step_rel fuel = ITreeExec sig h m fuel` by 6x fun_ext!
        let rec_eq_exec = {
            let c2 = build_exec_unfold_concl(cp.arena_mut());
            let u_f = cp.use_lemma(itree_exec_unfold, c2, vec![], vec![])?;
            let mut cur = cp.sym(u_f)?;
            let exec_f = {
                let a = cp.arena_mut();
                let c_ex = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w]);
                mk_app_many(a, c_ex, &[sig, h, m, fuel])
            };
            let nr_f = mk_nat_rec(cp.arena_mut(), rel_ty, base_rel, step_rel, fuel);
            let args_all = [st, prep, wv, tr, s_out, w_out];
            let vars_rev = [(9, w), (8, s), (7, tr_ty), (6, w), (5, opt_p), (4, s)];
            let mut cod = b;
            for (idx, &(vid, vty)) in vars_rev.iter().enumerate() {
                let prefix_len = 5 - idx;
                let f_tm = mk_app_many(cp.arena_mut(), nr_f, &args_all[..prefix_len]);
                let g_tm = mk_app_many(cp.arena_mut(), exec_f, &args_all[..prefix_len]);
                cur = cp.fun_ext_from_pointwise(vty, cod, vid, f_tm, g_tm, cur)?;
                cod = cp.arena_mut().ty_fun(vty, cod);
            }
            cur
        };
        let s_f = cp.arena_mut().mk_app(step_rel, fuel);
        let mut rep_eq = cp.app_eq(s_f, rec_eq_exec)?;
        for &arg in &[st, prep, wv, tr, s_out, w_out] {
            let r_arg = cp.refl(arg)?;
            rep_eq = cp.mk_comb(rep_eq, r_arg)?;
        }
        let exec_f = {
            let a = cp.arena_mut();
            let c_ex = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w]);
            mk_app_many(a, c_ex, &[sig, h, m, fuel])
        };
        let beta_s = cp.beta_reduce_n(step_rel, &[fuel, exec_f, st, prep, wv, tr, s_out, w_out])?;
        cp.trans_chain(&[u_suc, app_eq, rep_eq, beta_s])
    })?;

    Ok((itree_exec_zero, itree_exec_suc))
}

#[allow(clippy::too_many_arguments)]
fn use_itree_exec_zero(
    cp: &mut CombProof<'_>,
    itree_exec_zero: Hash,
    s: TypeId,
    q: TypeId,
    p: TypeId,
    r: TypeId,
    w: TypeId,
    sig: TermId,
    h: TermId,
    m: TermId,
    st: TermId,
    prep: TermId,
    wv: TermId,
    tr: TermId,
    sout: TermId,
    wout: TermId,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let vs = a.ty_var(0);
        let vq = a.ty_var(1);
        let vp = a.ty_var(2);
        let vr = a.ty_var(3);
        let vw = a.ty_var(4);
        let b = a.ty_bool();
        let o_p = ty_option(a, vp);
        let e_ty = ty_trace_event(a, vq, vp, vr);
        let t_ty = ty_list(a, e_ty);
        let sig_ty = ty_eff_sig(a, vq, vp);
        let h_ty = ty_handler(a, vw, vq, vp);
        let m_ty = ty_itree(a, vs, vq, vp, vr);
        let x0 = a.mk_fvar(0, sig_ty);
        let x1 = a.mk_fvar(1, h_ty);
        let x2 = a.mk_fvar(2, m_ty);
        let x4 = a.mk_fvar(4, vs);
        let x5 = a.mk_fvar(5, o_p);
        let x6 = a.mk_fvar(6, vw);
        let x7 = a.mk_fvar(7, t_ty);
        let x8 = a.mk_fvar(8, vs);
        let x9 = a.mk_fvar(9, vw);
        let z = mk_nat_zero(a);
        let c_ex = a.mk_const(C_ITREE_EXEC, vec![vs, vq, vp, vr, vw]);
        let lhs = mk_app_many(a, c_ex, &[x0, x1, x2, z, x4, x5, x6, x7, x8, x9]);
        let nil_tr = mk_nil(a, e_ty);
        let eq_tr = a.mk_eq_typed(t_ty, x7, nil_tr);
        let eq_s = a.mk_eq_typed(vs, x8, x4);
        let eq_w = a.mk_eq_typed(vw, x9, x6);
        let eq_sw = mk_c_and(a, eq_s, eq_w);
        let rhs = mk_c_and(a, eq_tr, eq_sw);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let sig_ty = ty_eff_sig(cp.arena_mut(), q, p);
    let h_ty = ty_handler(cp.arena_mut(), w, q, p);
    let m_ty = ty_itree(cp.arena_mut(), s, q, p, r);
    let opt_p = ty_option(cp.arena_mut(), p);
    let tr_ty = ty_trace(cp.arena_mut(), q, p, r);
    cp.use_lemma(
        itree_exec_zero,
        concl,
        vec![(0, s), (1, q), (2, p), (3, r), (4, w)],
        vec![
            (0, sig_ty, sig),
            (1, h_ty, h),
            (2, m_ty, m),
            (4, s, st),
            (5, opt_p, prep),
            (6, w, wv),
            (7, tr_ty, tr),
            (8, s, sout),
            (9, w, wout),
        ],
    )
}

#[allow(clippy::too_many_arguments)]
fn use_itree_exec_suc(
    cp: &mut CombProof<'_>,
    itree_exec_suc: Hash,
    s: TypeId,
    q: TypeId,
    p: TypeId,
    r: TypeId,
    w: TypeId,
    sig: TermId,
    h: TermId,
    m: TermId,
    fv: TermId,
    st: TermId,
    prep: TermId,
    wv: TermId,
    tr: TermId,
    sout: TermId,
    wout: TermId,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let vs = a.ty_var(0);
        let vq = a.ty_var(1);
        let vp = a.ty_var(2);
        let vr = a.ty_var(3);
        let vw = a.ty_var(4);
        let b = a.ty_bool();
        let nat = ty_nat(a);
        let o_p = ty_option(a, vp);
        let t_ty = ty_trace(a, vq, vp, vr);
        let sig_ty = ty_eff_sig(a, vq, vp);
        let h_ty = ty_handler(a, vw, vq, vp);
        let m_ty = ty_itree(a, vs, vq, vp, vr);
        let x0 = a.mk_fvar(0, sig_ty);
        let x1 = a.mk_fvar(1, h_ty);
        let x2 = a.mk_fvar(2, m_ty);
        let x3 = a.mk_fvar(3, nat);
        let x4 = a.mk_fvar(4, vs);
        let x5 = a.mk_fvar(5, o_p);
        let x6 = a.mk_fvar(6, vw);
        let x7 = a.mk_fvar(7, t_ty);
        let x8 = a.mk_fvar(8, vs);
        let x9 = a.mk_fvar(9, vw);
        let sx3 = mk_nat_suc(a, x3);
        let c_ex = a.mk_const(C_ITREE_EXEC, vec![vs, vq, vp, vr, vw]);
        let lhs = mk_app_many(a, c_ex, &[x0, x1, x2, sx3, x4, x5, x6, x7, x8, x9]);
        let exec_f = mk_app_many(a, c_ex, &[x0, x1, x2, x3]);
        let rhs = build_exec_step_body(a, vs, vq, vp, vr, vw, x0, x1, x2, exec_f, x4, x5, x6, x7, x8, x9);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let nat = ty_nat(cp.arena_mut());
    let sig_ty = ty_eff_sig(cp.arena_mut(), q, p);
    let h_ty = ty_handler(cp.arena_mut(), w, q, p);
    let m_ty = ty_itree(cp.arena_mut(), s, q, p, r);
    let opt_p = ty_option(cp.arena_mut(), p);
    let tr_ty = ty_trace(cp.arena_mut(), q, p, r);
    cp.use_lemma(
        itree_exec_suc,
        concl,
        vec![(0, s), (1, q), (2, p), (3, r), (4, w)],
        vec![
            (0, sig_ty, sig),
            (1, h_ty, h),
            (2, m_ty, m),
            (3, nat, fv),
            (4, s, st),
            (5, opt_p, prep),
            (6, w, wv),
            (7, tr_ty, tr),
            (8, s, sout),
            (9, w, wout),
        ],
    )
}

#[allow(clippy::too_many_arguments)]
fn use_itree_fwd_sim_unfold(
    cp: &mut CombProof<'_>,
    itree_fwd_sim_unfold: Hash,
    s1: TypeId,
    s2: TypeId,
    q: TypeId,
    p: TypeId,
    r: TypeId,
    rs: TermId,
    m1: TermId,
    m2: TermId,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let v0 = a.ty_var(0);
        let v1 = a.ty_var(1);
        let v2 = a.ty_var(2);
        let v3 = a.ty_var(3);
        let v4 = a.ty_var(4);
        let b = a.ty_bool();
        let fe = ty_fail_event(a);
        let rs_ty = ty_fun_many(a, &[v0, v1], b);
        let m1_ty = ty_itree(a, v0, v2, v3, v4);
        let m2_ty = ty_itree(a, v1, v2, v3, v4);
        let o_p = ty_option(a, v3);
        let sr2_ty = ty_step_res(a, v1, v2, v4);
        let x0 = a.mk_fvar(0, rs_ty);
        let x1 = a.mk_fvar(1, m1_ty);
        let x2 = a.mk_fvar(2, m2_ty);
        let c_fs = a.mk_const(C_ITREE_FWD_SIM, vec![v0, v1, v2, v3, v4]);
        let lhs = mk_app3(a, c_fs, x0, x1, x2);
        let c_in1 = a.mk_const(C_ITREE_INIT, vec![v0, v2, v3, v4]);
        let init1 = a.mk_app(c_in1, x1);
        let c_in2 = a.mk_const(C_ITREE_INIT, vec![v1, v2, v3, v4]);
        let init2 = a.mk_app(c_in2, x2);
        let c_r1 = a.mk_const(C_ITREE_RECOVER, vec![v0, v2, v3, v4]);
        let rec1 = a.mk_app(c_r1, x1);
        let c_r2 = a.mk_const(C_ITREE_RECOVER, vec![v1, v2, v3, v4]);
        let rec2 = a.mk_app(c_r2, x2);
        let c_s1 = a.mk_const(C_ITREE_STEP, vec![v0, v2, v3, v4]);
        let step1 = a.mk_app(c_s1, x1);
        let c_s2 = a.mk_const(C_ITREE_STEP, vec![v1, v2, v3, v4]);
        let step2 = a.mk_app(c_s2, x2);
        let z1 = a.mk_fvar(10, v0);
        let z2 = a.mk_fvar(11, v1);
        let zp = a.mk_fvar(12, o_p);
        let sr1 = mk_app2(a, step1, z1, zp);
        let sr2 = mk_app2(a, step2, z2, zp);
        let rv = a.mk_fvar(20, v4);
        let c_ret2 = a.mk_const(C_STEP_RET, vec![v1, v2, v4]);
        let ret2_rv = a.mk_app(c_ret2, rv);
        let eq_ret2 = a.mk_eq_typed(sr2_ty, sr2, ret2_rv);
        let on_ret = mk_lam(a, 20, v4, eq_ret2);
        let z1n = a.mk_fvar(21, v0);
        let zq = a.mk_fvar(22, v2);
        let z2n = a.mk_fvar(23, v1);
        let c_req2 = a.mk_const(C_STEP_REQ, vec![v1, v2, v4]);
        let req2_a = mk_app2(a, c_req2, z2n, zq);
        let eq_req2 = a.mk_eq_typed(sr2_ty, sr2, req2_a);
        let rs_n = mk_app2(a, x0, z1n, z2n);
        let req_c = mk_c_and(a, eq_req2, rs_n);
        let req_ex = mk_c_exists(a, 23, v1, req_c);
        let on_req = mk_lam_many(a, &[(21, v0), (22, v2)], req_ex);
        let c_tau2 = a.mk_const(C_STEP_TAU, vec![v1, v2, v4]);
        let tau2_a = a.mk_app(c_tau2, z2n);
        let eq_tau2 = a.mk_eq_typed(sr2_ty, sr2, tau2_a);
        let tau_c = mk_c_and(a, eq_tau2, rs_n);
        let tau_ex = mk_c_exists(a, 23, v1, tau_c);
        let on_tau = mk_lam(a, 21, v0, tau_ex);
        let zfe = a.mk_fvar(24, fe);
        let c_flt2 = a.mk_const(C_STEP_FAULT, vec![v1, v2, v4]);
        let flt2_a = a.mk_app(c_flt2, zfe);
        let eq_flt2 = a.mk_eq_typed(sr2_ty, sr2, flt2_a);
        let on_flt = mk_lam(a, 24, fe, eq_flt2);
        let c_case1 = a.mk_const(C_STEP_RES_CASE, vec![v0, v2, v4, b]);
        let sm = mk_app_many(a, c_case1, &[sr1, on_ret, on_req, on_tau, on_flt]);
        let sm_fa = mk_c_forall(a, 12, o_p, sm);
        let rz1 = a.mk_app(rec1, z1);
        let rz2 = a.mk_app(rec2, z2);
        let rec_ok = mk_app2(a, x0, rz1, rz2);
        let both = mk_c_and(a, rec_ok, sm_fa);
        let rs_z = mk_app2(a, x0, z1, z2);
        let imp = mk_c_imp(a, rs_z, both);
        let fa_z2 = mk_c_forall(a, 11, v1, imp);
        let body_all = mk_c_forall(a, 10, v0, fa_z2);
        let init_ok = mk_app2(a, x0, init1, init2);
        let rhs = mk_c_and(a, init_ok, body_all);
        a.mk_eq_typed(b, lhs, rhs)
    };
    let b = cp.arena().ty_bool();
    let rs_ty = ty_fun_many(cp.arena_mut(), &[s1, s2], b);
    let m1_ty = ty_itree(cp.arena_mut(), s1, q, p, r);
    let m2_ty = ty_itree(cp.arena_mut(), s2, q, p, r);
    cp.use_lemma(
        itree_fwd_sim_unfold,
        concl,
        vec![(0, s1), (1, s2), (2, q), (3, p), (4, r)],
        vec![(0, rs_ty, rs), (1, m1_ty, m1), (2, m2_ty, m2)],
    )
}

fn dest_or_term(a: &HolArena, tm: TermId) -> Result<(TermId, TermId), CombError> {
    match a.terms.get(tm)?.clone() {
        holw_core::hol::TermKind::App(f, rhs) => match a.terms.get(f)?.clone() {
            holw_core::hol::TermKind::App(_, lhs) => Ok((lhs, rhs)),
            _ => Err(CombError::Rule("expected disjunction")),
        },
        _ => Err(CombError::Rule("expected disjunction")),
    }
}

fn extract_step_res_case_branches(
    a: &HolArena,
    app_tm: TermId,
) -> Result<(TermId, TermId, TermId, TermId), CombError> {
    let mut cur = app_tm;
    let mut args = Vec::with_capacity(5);
    for _ in 0..5 {
        match a.terms.get(cur)?.clone() {
            holw_core::hol::TermKind::App(f, arg) => {
                args.push(arg);
                cur = f;
            }
            _ => return Err(CombError::Rule("expected 5-arg StepResCase")),
        }
    }
    Ok((args[3], args[2], args[1], args[0]))
}

#[allow(clippy::too_many_arguments)]
fn admit_itree_sim_lemmas(
    core: &mut Core,
    pc: &ProofCombinatorHashes,
    step_res_case_ret: Hash,
    step_res_case_req: Hash,
    step_res_case_tau: Hash,
    step_res_case_fault: Hash,
    step_res_cases: Hash,
    itree_exec_zero: Hash,
    itree_exec_suc: Hash,
    itree_fwd_sim_unfold: Hash,
    itree_trace_of_unfold: Hash,
    itree_refines_unfold: Hash,
) -> Result<(Hash, Hash), CombError> {
    let l: &LogicHashes = &pc.na.nl.logic;

    // 1. itree_sim_exec
    let itree_sim_exec = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s1, s2, q, p, r, w, sig, h, rs, m1, m2, nat, opt_p, ev_ty, tr_ty, fe, b) = {
            let a = cp.arena_mut();
            let s1 = a.ty_var(0);
            let s2 = a.ty_var(1);
            let q = a.ty_var(2);
            let p = a.ty_var(3);
            let r = a.ty_var(4);
            let w = a.ty_var(5);
            let b = a.ty_bool();
            let nat = ty_nat(a);
            let opt_p = ty_option(a, p);
            let ev_ty = ty_trace_event(a, q, p, r);
            let tr_ty = ty_list(a, ev_ty);
            let fe = ty_fail_event(a);
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let rs_ty = ty_fun_many(a, &[s1, s2], b);
            let m1_ty = ty_itree(a, s1, q, p, r);
            let m2_ty = ty_itree(a, s2, q, p, r);
            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let rs = a.mk_fvar(2, rs_ty);
            let m1 = a.mk_fvar(3, m1_ty);
            let m2 = a.mk_fvar(4, m2_ty);
            (s1, s2, q, p, r, w, sig, h, rs, m1, m2, nat, opt_p, ev_ty, tr_ty, fe, b)
        };

        let fwd_sim_tm = {
            let a = cp.arena_mut();
            let c = a.mk_const(C_ITREE_FWD_SIM, vec![s1, s2, q, p, r]);
            mk_app3(a, c, rs, m1, m2)
        };

        let mk_p_body = |a: &mut HolArena, f_tm: TermId| -> TermId {
            let x1 = a.mk_fvar(10, s1);
            let x2 = a.mk_fvar(11, s2);
            let prep = a.mk_fvar(12, opt_p);
            let wv = a.mk_fvar(13, w);
            let tr = a.mk_fvar(14, tr_ty);
            let x1_out = a.mk_fvar(15, s1);
            let w_out = a.mk_fvar(16, w);
            let x2_out = a.mk_fvar(17, s2);
            let r_x = mk_app2(a, rs, x1, x2);
            let c1 = a.mk_const(C_ITREE_EXEC, vec![s1, q, p, r, w]);
            let ex1 = mk_app_many(a, c1, &[sig, h, m1, f_tm, x1, prep, wv, tr, x1_out, w_out]);
            let c2 = a.mk_const(C_ITREE_EXEC, vec![s2, q, p, r, w]);
            let ex2 = mk_app_many(a, c2, &[sig, h, m2, f_tm, x2, prep, wv, tr, x2_out, w_out]);
            let r_out = mk_app2(a, rs, x1_out, x2_out);
            let conj = mk_c_and(a, ex2, r_out);
            let goal = mk_c_exists(a, 17, s2, conj);
            let imp2 = mk_c_imp(a, ex1, goal);
            let mut res = mk_c_imp(a, r_x, imp2);
            for &(vid, vty) in [
                (16, w),
                (15, s1),
                (14, tr_ty),
                (13, w),
                (12, opt_p),
                (11, s2),
                (10, s1),
            ]
            .iter()
            {
                res = mk_c_forall(a, vid, vty, res);
            }
            res
        };

        let f_var = cp.arena_mut().mk_fvar(5, nat);
        let pred_f = {
            let body = mk_p_body(cp.arena_mut(), f_var);
            mk_lam(cp.arena_mut(), 5, nat, body)
        };

        // Base case: P(0)
        let base_step = {
            let (x1, x2, prep, wv, tr, x1_out, w_out, r_x, ex1_0) = {
                let a = cp.arena_mut();
                let x1 = a.mk_fvar(10, s1);
                let x2 = a.mk_fvar(11, s2);
                let prep = a.mk_fvar(12, opt_p);
                let wv = a.mk_fvar(13, w);
                let tr = a.mk_fvar(14, tr_ty);
                let x1_out = a.mk_fvar(15, s1);
                let w_out = a.mk_fvar(16, w);
                let r_x = mk_app2(a, rs, x1, x2);
                let z = mk_nat_zero(a);
                let c1 = a.mk_const(C_ITREE_EXEC, vec![s1, q, p, r, w]);
                let ex1_0 = mk_app_many(a, c1, &[sig, h, m1, z, x1, prep, wv, tr, x1_out, w_out]);
                (x1, x2, prep, wv, tr, x1_out, w_out, r_x, ex1_0)
            };
            let h_r = cp.assume(r_x);
            let h_ex1 = cp.assume(ex1_0);
            let u1 = use_itree_exec_zero(cp, itree_exec_zero, s1, q, p, r, w, sig, h, m1, x1, prep, wv, tr, x1_out, w_out)?;
            let c1 = cp.eq_mp(u1, h_ex1)?;
            let eq_tr = cp.conj_l(l, c1)?;
            let eq_sw = cp.conj_r(l, c1)?;
            let eq_x1 = cp.conj_l(l, eq_sw)?;
            let eq_w = cp.conj_r(l, eq_sw)?;
            let r_x2 = cp.refl(x2)?;
            let sw2 = cp.conj(l, r_x2, eq_w)?;
            let c2 = cp.conj(l, eq_tr, sw2)?;
            let u2 = use_itree_exec_zero(cp, itree_exec_zero, s2, q, p, r, w, sig, h, m2, x2, prep, wv, tr, x2, w_out)?;
            let h_ex2 = cp.eq_mp_rev(u2, c2)?;
            let r_out = {
                let ctx = {
                    let a = cp.arena_mut();
                    let v = a.mk_fvar(90, s1);
                    let app = mk_app2(a, rs, v, x2);
                    mk_lam(a, 90, s1, app)
                };
                let eq_r = cp.rewrite_ctx(ctx, eq_x1)?;
                cp.eq_mp_rev(eq_r, h_r)?
            };
            let conj = cp.conj(l, h_ex2, r_out)?;
            let pred_ex = {
                let a = cp.arena_mut();
                let x2_out = a.mk_fvar(17, s2);
                let z = mk_nat_zero(a);
                let c2 = a.mk_const(C_ITREE_EXEC, vec![s2, q, p, r, w]);
                let ex2 = mk_app_many(a, c2, &[sig, h, m2, z, x2, prep, wv, tr, x2_out, w_out]);
                let ro = mk_app2(a, rs, x1_out, x2_out);
                let cnd = mk_c_and(a, ex2, ro);
                mk_lam(a, 17, s2, cnd)
            };
            let ex_g = cp.exists_intro(l, s2, pred_ex, x2, conj)?;
            let d = cp.disch_many(l, &[r_x, ex1_0], ex_g)?;
            let fa = cp.forall_intro_many(
                l,
                &[(10, s1), (11, s2), (12, opt_p), (13, w), (14, tr_ty), (15, s1), (16, w)],
                d,
            )?;
            let z = mk_nat_zero(cp.arena_mut());
            let b_eq = cp.beta(pred_f, z)?;
            cp.eq_mp_rev(b_eq, fa)?
        };

        let u_sim = use_itree_fwd_sim_unfold(cp, itree_fwd_sim_unfold, s1, s2, q, p, r, rs, m1, m2)?;
        let a_sim = cp.assume(fwd_sim_tm);
        let h_sim_unfolded = cp.eq_mp(u_sim, a_sim)?;
        let sim_step_all = cp.conj_r(l, h_sim_unfolded)?;

        // Inductive step: P(f) ==> P(Suc f)
        let ind_step = {
            let pf_tm = cp.arena_mut().mk_app(pred_f, f_var);
            let h_pf_raw = cp.assume(pf_tm);
            let b_pf = cp.beta(pred_f, f_var)?;
            let h_ih = cp.eq_mp(b_pf, h_pf_raw)?;

            let (x1, x2, prep, wv, tr, x1_out, w_out, r_x, sf, ex1_s) = {
                let a = cp.arena_mut();
                let x1 = a.mk_fvar(10, s1);
                let x2 = a.mk_fvar(11, s2);
                let prep = a.mk_fvar(12, opt_p);
                let wv = a.mk_fvar(13, w);
                let tr = a.mk_fvar(14, tr_ty);
                let x1_out = a.mk_fvar(15, s1);
                let w_out = a.mk_fvar(16, w);
                let r_x = mk_app2(a, rs, x1, x2);
                let sf = mk_nat_suc(a, f_var);
                let c1 = a.mk_const(C_ITREE_EXEC, vec![s1, q, p, r, w]);
                let ex1_s = mk_app_many(a, c1, &[sig, h, m1, sf, x1, prep, wv, tr, x1_out, w_out]);
                (x1, x2, prep, wv, tr, x1_out, w_out, r_x, sf, ex1_s)
            };
            let h_r = cp.assume(r_x);
            let h_ex1 = cp.assume(ex1_s);
            let u1 = use_itree_exec_suc(cp, itree_exec_suc, s1, q, p, r, w, sig, h, m1, f_var, x1, prep, wv, tr, x1_out, w_out)?;
            let dis1 = cp.eq_mp(u1, h_ex1)?;

            let sim_el = cp.forall_elim_many(l, sim_step_all, &[x1, x2])?;
            let sim_x12 = cp.mp(l, sim_el, h_r)?;
            let sim_rec_ok = cp.conj_l(l, sim_x12)?;
            let sim_step_all_p = cp.conj_r(l, sim_x12)?;
            let sim_step_ok = cp.forall_elim(l, sim_step_all_p, prep)?;

            let pred_goal = {
                let a = cp.arena_mut();
                let x2_out = a.mk_fvar(17, s2);
                let c2 = a.mk_const(C_ITREE_EXEC, vec![s2, q, p, r, w]);
                let ex2 = mk_app_many(a, c2, &[sig, h, m2, sf, x2, prep, wv, tr, x2_out, w_out]);
                let ro = mk_app2(a, rs, x1_out, x2_out);
                let cnd = mk_c_and(a, ex2, ro);
                mk_lam(a, 17, s2, cnd)
            };

            let (step_d1, cl_cr1) = dest_or_term(cp.arena(), dis1.concl)?;
            let (sr1, sr2) = {
                let a = cp.arena_mut();
                let cs1 = a.mk_const(C_ITREE_STEP, vec![s1, q, p, r]);
                let step1 = a.mk_app(cs1, m1);
                let cs2 = a.mk_const(C_ITREE_STEP, vec![s2, q, p, r]);
                let step2 = a.mk_app(cs2, m2);
                (mk_app2(a, step1, x1, prep), mk_app2(a, step2, x2, prep))
            };
            let (fr1, fq1, ft1, ff1) = extract_step_res_case_branches(cp.arena(), step_d1)?;
            let (sfr, sfq, sft, sff) = extract_step_res_case_branches(cp.arena(), sim_step_ok.concl)?;

            #[allow(clippy::type_complexity)]
            let build_u2_parts = |cp: &mut CombProof<'_>, x2_out_tm: TermId| -> Result<(Step, TermId, TermId, TermId, TermId, TermId, TermId), CombError> {
                let u2 = use_itree_exec_suc(cp, itree_exec_suc, s2, q, p, r, w, sig, h, m2, f_var, x2, prep, wv, tr, x2_out_tm, w_out)?;
                let rhs = match cp.arena().terms.get(u2.concl)?.clone() {
                    holw_core::hol::TermKind::App(_, rhs) => rhs,
                    _ => return Err(CombError::Rule("expected eq in u2")),
                };
                let (d_l, d_r) = dest_or_term(cp.arena(), rhs)?;
                let (fr2, fq2, ft2, ff2) = extract_step_res_case_branches(cp.arena(), d_l)?;
                Ok((u2, d_l, d_r, fr2, fq2, ft2, ff2))
            };

            let rewrite_sr_case = |cp: &mut CombProof<'_>,
                                   ss: TypeId,
                                   eq_sr: Step,
                                   fr_f: TermId,
                                   fq_f: TermId,
                                   ft_f: TermId,
                                   ff_f: TermId|
             -> Result<Step, CombError> {
                let ctx = {
                    let a = cp.arena_mut();
                    let t_sr = ty_step_res(a, ss, q, r);
                    let v = a.mk_fvar(95, t_sr);
                    let cc = a.mk_const(C_STEP_RES_CASE, vec![ss, q, r, b]);
                    let app = mk_app_many(a, cc, &[v, fr_f, fq_f, ft_f, ff_f]);
                    mk_lam(a, 95, t_sr, app)
                };
                cp.rewrite_ctx(ctx, eq_sr)
            };

            // Branch 1: step_d1
            let br_step = {
                let h_d1 = cp.assume(step_d1);
                let sr1_cases = {
                    let concl = {
                        let a = cp.arena_mut();
                        let v0 = a.ty_var(0);
                        let v1 = a.ty_var(1);
                        let v2 = a.ty_var(2);
                        let tres = ty_step_res(a, v0, v1, v2);
                        let vsr = a.mk_fvar(0, tres);
                        let rv = a.mk_fvar(10, v2);
                        let sv = a.mk_fvar(11, v0);
                        let qv = a.mk_fvar(12, v1);
                        let ev = a.mk_fvar(13, fe);
                        let c_ret = a.mk_const(C_STEP_RET, vec![v0, v1, v2]);
                        let c_req = a.mk_const(C_STEP_REQ, vec![v0, v1, v2]);
                        let c_tau = a.mk_const(C_STEP_TAU, vec![v0, v1, v2]);
                        let c_flt = a.mk_const(C_STEP_FAULT, vec![v0, v1, v2]);
                        let a_ret = a.mk_app(c_ret, rv);
                        let a_req = mk_app2(a, c_req, sv, qv);
                        let a_tau = a.mk_app(c_tau, sv);
                        let a_flt = a.mk_app(c_flt, ev);
                        let eq_ret = a.mk_eq_typed(tres, vsr, a_ret);
                        let eq_req = a.mk_eq_typed(tres, vsr, a_req);
                        let eq_tau = a.mk_eq_typed(tres, vsr, a_tau);
                        let eq_flt = a.mk_eq_typed(tres, vsr, a_flt);
                        let e_ret = mk_c_exists(a, 10, v2, eq_ret);
                        let e_req_q = mk_c_exists(a, 12, v1, eq_req);
                        let e_req = mk_c_exists(a, 11, v0, e_req_q);
                        let e_tau = mk_c_exists(a, 11, v0, eq_tau);
                        let e_flt = mk_c_exists(a, 13, fe, eq_flt);
                        let o1 = mk_c_or(a, e_tau, e_flt);
                        let o2 = mk_c_or(a, e_req, o1);
                        mk_c_or(a, e_ret, o2)
                    };
                    let tres1 = ty_step_res(cp.arena_mut(), s1, q, r);
                    cp.use_lemma(step_res_cases, concl, vec![(0, s1), (1, q), (2, r)], vec![(0, tres1, sr1)])?
                };

                let tres1 = ty_step_res(cp.arena_mut(), s1, q, r);
                let (rv_c, sv_c, qv_c, ev_c) = {
                    let a = cp.arena_mut();
                    (a.mk_fvar(60, r), a.mk_fvar(61, s1), a.mk_fvar(62, q), a.mk_fvar(63, fe))
                };
                let (eq_ret_tm, eq_req_tm, eq_tau_tm, eq_flt_tm) = {
                    let a = cp.arena_mut();
                    let c_ret = a.mk_const(C_STEP_RET, vec![s1, q, r]);
                    let c_req = a.mk_const(C_STEP_REQ, vec![s1, q, r]);
                    let c_tau = a.mk_const(C_STEP_TAU, vec![s1, q, r]);
                    let c_flt = a.mk_const(C_STEP_FAULT, vec![s1, q, r]);
                    let a_ret = a.mk_app(c_ret, rv_c);
                    let a_req = mk_app2(a, c_req, sv_c, qv_c);
                    let a_tau = a.mk_app(c_tau, sv_c);
                    let a_flt = a.mk_app(c_flt, ev_c);
                    (
                        a.mk_eq_typed(tres1, sr1, a_ret),
                        a.mk_eq_typed(tres1, sr1, a_req),
                        a.mk_eq_typed(tres1, sr1, a_tau),
                        a.mk_eq_typed(tres1, sr1, a_flt),
                    )
                };
                let ex_ret_tm = mk_c_exists(cp.arena_mut(), 60, r, eq_ret_tm);
                let ex_req_q_tm = mk_c_exists(cp.arena_mut(), 62, q, eq_req_tm);
                let ex_req_tm = mk_c_exists(cp.arena_mut(), 61, s1, ex_req_q_tm);
                let ex_tau_tm = mk_c_exists(cp.arena_mut(), 61, s1, eq_tau_tm);
                let ex_flt_tm = mk_c_exists(cp.arena_mut(), 63, fe, eq_flt_tm);
                let d_tf_tm = mk_c_or(cp.arena_mut(), ex_tau_tm, ex_flt_tm);
                let d_rtf_tm = mk_c_or(cp.arena_mut(), ex_req_tm, d_tf_tm);

                // Case 1a: StepRet
                let c_ret = {
                    let h_ex = cp.assume(ex_ret_tm);
                    let h_eq = cp.assume(eq_ret_tm);
                    let rw1 = rewrite_sr_case(cp, s1, h_eq, fr1, fq1, ft1, ff1)?;
                    let red1 = use_step_res_case_ret(cp, step_res_case_ret, s1, q, r, b, rv_c, fr1, fq1, ft1, ff1)?;
                    let b1 = cp.beta(fr1, rv_c)?;
                    let t1 = cp.trans_chain(&[rw1, red1, b1])?;
                    let h_body1 = cp.eq_mp(t1, h_d1)?;
                    let eq_tr = cp.conj_l(l, h_body1)?;
                    let eq_sw = cp.conj_r(l, h_body1)?;
                    let eq_x1 = cp.conj_l(l, eq_sw)?;
                    let eq_w = cp.conj_r(l, eq_sw)?;

                    let rw_sim = rewrite_sr_case(cp, s1, h_eq, sfr, sfq, sft, sff)?;
                    let red_sim = use_step_res_case_ret(cp, step_res_case_ret, s1, q, r, b, rv_c, sfr, sfq, sft, sff)?;
                    let b_sim = cp.beta(sfr, rv_c)?;
                    let t_sim = cp.trans_chain(&[rw_sim, red_sim, b_sim])?;
                    let sr2_eq = cp.eq_mp(t_sim, sim_step_ok)?;

                    let (u2, _d2, cr2, fr2, fq2, ft2, ff2) = build_u2_parts(cp, x2)?;
                    let rw2 = rewrite_sr_case(cp, s2, sr2_eq, fr2, fq2, ft2, ff2)?;
                    let red2 = use_step_res_case_ret(cp, step_res_case_ret, s2, q, r, b, rv_c, fr2, fq2, ft2, ff2)?;
                    let b2 = cp.beta(fr2, rv_c)?;
                    let t2 = cp.trans_chain(&[rw2, red2, b2])?;
                    let r_x2 = cp.refl(x2)?;
                    let sw2 = cp.conj(l, r_x2, eq_w)?;
                    let body2 = cp.conj(l, eq_tr, sw2)?;
                    let d2_step = cp.eq_mp_rev(t2, body2)?;
                    let or2 = cp.or_intro_l(l, d2_step, cr2)?;
                    let ex2_s = cp.eq_mp_rev(u2, or2)?;
                    let r_out = {
                        let ctx = {
                            let a = cp.arena_mut();
                            let v = a.mk_fvar(90, s1);
                            let app = mk_app2(a, rs, v, x2);
                            mk_lam(a, 90, s1, app)
                        };
                        let rw_r = cp.rewrite_ctx(ctx, eq_x1)?;
                        cp.eq_mp_rev(rw_r, h_r)?
                    };
                    let cj = cp.conj(l, ex2_s, r_out)?;
                    let g = cp.exists_intro(l, s2, pred_goal, x2, cj)?;
                    cp.exists_elim(l, h_ex, 60, r, g)?
                };

                // Case 1b: StepReq
                let c_req = {
                    let h_ex_s = cp.assume(ex_req_tm);
                    let h_ex_q = cp.assume(ex_req_q_tm);
                    let h_eq = cp.assume(eq_req_tm);
                    let rw1 = rewrite_sr_case(cp, s1, h_eq, fr1, fq1, ft1, ff1)?;
                    let red1 = use_step_res_case_req(cp, step_res_case_req, s1, q, r, b, sv_c, qv_c, fr1, fq1, ft1, ff1)?;
                    let b1 = cp.beta_reduce_n(fq1, &[sv_c, qv_c])?;
                    let t1 = cp.trans_chain(&[rw1, red1, b1])?;
                    let h_body1 = cp.eq_mp(t1, h_d1)?;
                    let h_vreq = cp.conj_l(l, h_body1)?;
                    let h_ex_rep = cp.conj_r(l, h_body1)?;

                    let rw_sim = rewrite_sr_case(cp, s1, h_eq, sfr, sfq, sft, sff)?;
                    let red_sim = use_step_res_case_req(cp, step_res_case_req, s1, q, r, b, sv_c, qv_c, sfr, sfq, sft, sff)?;
                    let b_sim = cp.beta_reduce_n(sfq, &[sv_c, qv_c])?;
                    let t_sim = cp.trans_chain(&[rw_sim, red_sim, b_sim])?;
                    let h_sim_ex = cp.eq_mp(t_sim, sim_step_ok)?;

                    let s2n = cp.arena_mut().mk_fvar(64, s2);
                    let sim_conj_tm = {
                        let a = cp.arena_mut();
                        let sr2_ty = ty_step_res(a, s2, q, r);
                        let c_req2 = a.mk_const(C_STEP_REQ, vec![s2, q, r]);
                        let a_req2 = mk_app2(a, c_req2, s2n, qv_c);
                        let eq = a.mk_eq_typed(sr2_ty, sr2, a_req2);
                        let rn = mk_app2(a, rs, sv_c, s2n);
                        mk_c_and(a, eq, rn)
                    };
                    let h_sim_c = cp.assume(sim_conj_tm);
                    let sr2_eq = cp.conj_l(l, h_sim_c)?;
                    let r_sn = cp.conj_r(l, h_sim_c)?;

                    let rep_v = cp.arena_mut().mk_fvar(65, p);
                    let wn_v = cp.arena_mut().mk_fvar(66, w);
                    let tr_tail_v = cp.arena_mut().mk_fvar(67, tr_ty);
                    let fev_v = cp.arena_mut().mk_fvar(68, fe);

                    let (hstep_tm, vrep_tm, ok_br1_tm, fc_br1_tm, tt_conj_tm, fe_conj_tm) = {
                        let a = cp.arena_mut();
                        let b8 = ty_bv8(a);
                        let c_hs = a.mk_const(C_HANDLER_STEP, vec![w, q, p]);
                        let h_step = a.mk_app(c_hs, h);
                        let c_vr = a.mk_const(C_SIG_VALID_REPLY, vec![q, p]);
                        let sig_vrep = a.mk_app(c_vr, sig);
                        let c_tg = a.mk_const(C_SIG_TAG_OF, vec![q, p]);
                        let sig_tag = a.mk_app(c_tg, sig);
                        let hstep_tm = mk_app_many(a, h_step, &[wv, qv_c, rep_v, wn_v]);
                        let vrep_tm = mk_app2(a, sig_vrep, qv_c, rep_v);
                        let c_eio = a.mk_const(C_EV_IO, vec![q, p, r]);
                        let ev_io = mk_app2(a, c_eio, qv_c, rep_v);
                        let some_r = mk_some(a, p, rep_v);
                        let c_ex1 = a.mk_const(C_ITREE_EXEC, vec![s1, q, p, r, w]);
                        let ex1_rec = mk_app_many(a, c_ex1, &[sig, h, m1, f_var, sv_c, some_r, wn_v, tr_tail_v, x1_out, w_out]);
                        let io_tr = mk_cons(a, ev_ty, ev_io, tr_tail_v);
                        let eq_io = a.mk_eq_typed(tr_ty, tr, io_tr);
                        let tt_conj_tm = mk_c_and(a, eq_io, ex1_rec);
                        let ok_ex1_tm = mk_c_exists(a, 67, tr_ty, tt_conj_tm);
                        let ok_br1_tm = mk_c_and(a, vrep_tm, ok_ex1_tm);

                        let dom_tag = a.mk_const(C_FAIL_TRACE_DOMAIN_TAG, Vec::new());
                        let c_efc = a.mk_const(C_EV_FAIL_CLOSED, vec![q, p, r]);
                        let ev_fc = mk_app2(a, c_efc, fev_v, dom_tag);
                        let c_ft = a.mk_const(C_FAIL_REQ_TAG, Vec::new());
                        let fev_tag = a.mk_app(c_ft, fev_v);
                        let req_tag = a.mk_app(sig_tag, qv_c);
                        let nil_tr = mk_nil(a, ev_ty);
                        let fc_tr = mk_cons(a, ev_ty, ev_fc, nil_tr);
                        let eq_fc_tr = a.mk_eq_typed(tr_ty, tr, fc_tr);
                        let eq_fc_tg = a.mk_eq_typed(b8, fev_tag, req_tag);
                        let eq_s1 = a.mk_eq_typed(s1, x1_out, x1);
                        let eq_w1 = a.mk_eq_typed(w, w_out, wv);
                        let eq_sw1 = mk_c_and(a, eq_s1, eq_w1);
                        let fc_in = mk_c_and(a, eq_fc_tg, eq_sw1);
                        let fe_conj_tm = mk_c_and(a, eq_fc_tr, fc_in);
                        let fc_ex1_tm = mk_c_exists(a, 68, fe, fe_conj_tm);
                        let nv = mk_c_not(a, vrep_tm);
                        let fc_br1_tm = mk_c_and(a, nv, fc_ex1_tm);
                        (hstep_tm, vrep_tm, ok_br1_tm, fc_br1_tm, tt_conj_tm, fe_conj_tm)
                    };
                    let or_br1 = mk_c_or(cp.arena_mut(), ok_br1_tm, fc_br1_tm);
                    let inner_wn_tm = mk_c_and(cp.arena_mut(), hstep_tm, or_br1);
                    let ex_wn_tm = mk_c_exists(cp.arena_mut(), 66, w, inner_wn_tm);
                    let h_ex_wn = cp.assume(ex_wn_tm);
                    let h_wn = cp.assume(inner_wn_tm);
                    let h_hstep = cp.conj_l(l, h_wn)?;
                    let h_or_br = cp.conj_r(l, h_wn)?;

                    let mk_ok2_for = |a: &mut HolArena, x2_o: TermId, rep_t: TermId, wn_t: TermId| -> TermId {
                        let c_vr = a.mk_const(C_SIG_VALID_REPLY, vec![q, p]);
                        let sig_vrep = a.mk_app(c_vr, sig);
                        let vr = mk_app2(a, sig_vrep, qv_c, rep_t);
                        let tt = a.mk_fvar(45, tr_ty);
                        let c_eio = a.mk_const(C_EV_IO, vec![q, p, r]);
                        let ev_io = mk_app2(a, c_eio, qv_c, rep_t);
                        let sr_p = mk_some(a, p, rep_t);
                        let c_ex2 = a.mk_const(C_ITREE_EXEC, vec![s2, q, p, r, w]);
                        let ex2_tt = mk_app_many(a, c_ex2, &[sig, h, m2, f_var, s2n, sr_p, wn_t, tt, x2_o, w_out]);
                        let io_tr = mk_cons(a, ev_ty, ev_io, tt);
                        let eq_io = a.mk_eq_typed(tr_ty, tr, io_tr);
                        let cnd = mk_c_and(a, eq_io, ex2_tt);
                        let ex = mk_c_exists(a, 45, tr_ty, cnd);
                        mk_c_and(a, vr, ex)
                    };

                    let mk_fc2_for = |a: &mut HolArena, x2_o: TermId, rep_t: TermId| -> TermId {
                        let b8 = ty_bv8(a);
                        let c_vr = a.mk_const(C_SIG_VALID_REPLY, vec![q, p]);
                        let sig_vrep = a.mk_app(c_vr, sig);
                        let vr = mk_app2(a, sig_vrep, qv_c, rep_t);
                        let nv = mk_c_not(a, vr);
                        let fe_b = a.mk_fvar(46, fe);
                        let dom_tag = a.mk_const(C_FAIL_TRACE_DOMAIN_TAG, Vec::new());
                        let c_efc = a.mk_const(C_EV_FAIL_CLOSED, vec![q, p, r]);
                        let ev_fc = mk_app2(a, c_efc, fe_b, dom_tag);
                        let c_ft = a.mk_const(C_FAIL_REQ_TAG, Vec::new());
                        let fev_tag = a.mk_app(c_ft, fe_b);
                        let c_tg = a.mk_const(C_SIG_TAG_OF, vec![q, p]);
                        let sig_tag = a.mk_app(c_tg, sig);
                        let req_tag = a.mk_app(sig_tag, qv_c);
                        let nil_tr = mk_nil(a, ev_ty);
                        let fc_tr = mk_cons(a, ev_ty, ev_fc, nil_tr);
                        let eq_fc_tr = a.mk_eq_typed(tr_ty, tr, fc_tr);
                        let eq_fc_tg = a.mk_eq_typed(b8, fev_tag, req_tag);
                        let eq_s2 = a.mk_eq_typed(s2, x2_o, x2);
                        let eq_w2 = a.mk_eq_typed(w, w_out, wv);
                        let eq_sw2 = mk_c_and(a, eq_s2, eq_w2);
                        let fc_in = mk_c_and(a, eq_fc_tg, eq_sw2);
                        let fc_all = mk_c_and(a, eq_fc_tr, fc_in);
                        let ex = mk_c_exists(a, 46, fe, fc_all);
                        mk_c_and(a, nv, ex)
                    };

                    // Sub-branch 1b-i: ok_br1
                    let br_ok = {
                        let h_ok = cp.assume(ok_br1_tm);
                        let h_vrep = cp.conj_l(l, h_ok)?;
                        let h_ex_tt = cp.conj_r(l, h_ok)?;
                        let h_tt = cp.assume(tt_conj_tm);
                        let eq_tr = cp.conj_l(l, h_tt)?;
                        let h_rec1 = cp.conj_r(l, h_tt)?;
                        let some_rep = mk_some(cp.arena_mut(), p, rep_v);
                        let ih_inst = cp.forall_elim_many(l, h_ih, &[sv_c, s2n, some_rep, wn_v, tr_tail_v, x1_out, w_out])?;
                        let ih_1 = cp.mp(l, ih_inst, r_sn)?;
                        let ih_res = cp.mp(l, ih_1, h_rec1)?;
                        let x2_out = cp.arena_mut().mk_fvar(69, s2);
                        let ih_body_tm = {
                            let a = cp.arena_mut();
                            let c2 = a.mk_const(C_ITREE_EXEC, vec![s2, q, p, r, w]);
                            let ex2_rec = mk_app_many(a, c2, &[sig, h, m2, f_var, s2n, some_rep, wn_v, tr_tail_v, x2_out, w_out]);
                            let ro = mk_app2(a, rs, x1_out, x2_out);
                            mk_c_and(a, ex2_rec, ro)
                        };
                        let h_ih_b = cp.assume(ih_body_tm);
                        let h_rec2 = cp.conj_l(l, h_ih_b)?;
                        let h_rout = cp.conj_r(l, h_ih_b)?;

                        let (u2, _d2, cr2, fr2, fq2, ft2, ff2) = build_u2_parts(cp, x2_out)?;
                        let rw2 = rewrite_sr_case(cp, s2, sr2_eq, fr2, fq2, ft2, ff2)?;
                        let red2 = use_step_res_case_req(cp, step_res_case_req, s2, q, r, b, s2n, qv_c, fr2, fq2, ft2, ff2)?;
                        let b2 = cp.beta_reduce_n(fq2, &[s2n, qv_c])?;
                        let t2 = cp.trans_chain(&[rw2, red2, b2])?;

                        let (pred_tt2, fc_br2_tm, pred_wn2, pred_rep2) = {
                            let a = cp.arena_mut();
                            let c_eio = a.mk_const(C_EV_IO, vec![q, p, r]);
                            let ev_io = mk_app2(a, c_eio, qv_c, rep_v);
                            let tt = a.mk_fvar(45, tr_ty);
                            let c2 = a.mk_const(C_ITREE_EXEC, vec![s2, q, p, r, w]);
                            let ex2_tt = mk_app_many(a, c2, &[sig, h, m2, f_var, s2n, some_rep, wn_v, tt, x2_out, w_out]);
                            let io_tr = mk_cons(a, ev_ty, ev_io, tt);
                            let eq_io = a.mk_eq_typed(tr_ty, tr, io_tr);
                            let cnd = mk_c_and(a, eq_io, ex2_tt);
                            let pred_tt2 = mk_lam(a, 45, tr_ty, cnd);

                            let fc_br2_tm = mk_fc2_for(a, x2_out, rep_v);

                            let c_hs = a.mk_const(C_HANDLER_STEP, vec![w, q, p]);
                            let h_step = a.mk_app(c_hs, h);
                            let wn_b = a.mk_fvar(44, w);
                            let hs_wn = mk_app_many(a, h_step, &[wv, qv_c, rep_v, wn_b]);
                            let ok_wn = mk_ok2_for(a, x2_out, rep_v, wn_b);
                            let or_wn = mk_c_or(a, ok_wn, fc_br2_tm);
                            let c_wn = mk_c_and(a, hs_wn, or_wn);
                            let pred_wn2 = mk_lam(a, 44, w, c_wn);

                            let rep_b = a.mk_fvar(43, p);
                            let hs_rb = mk_app_many(a, h_step, &[wv, qv_c, rep_b, wn_b]);
                            let ok_rb = mk_ok2_for(a, x2_out, rep_b, wn_b);
                            let fc_rb = mk_fc2_for(a, x2_out, rep_b);
                            let or_rb = mk_c_or(a, ok_rb, fc_rb);
                            let c_rb = mk_c_and(a, hs_rb, or_rb);
                            let ex_rb = mk_c_exists(a, 44, w, c_rb);
                            let pred_rep2 = mk_lam(a, 43, p, ex_rb);
                            (pred_tt2, fc_br2_tm, pred_wn2, pred_rep2)
                        };
                        let cj_tt = cp.conj(l, eq_tr, h_rec2)?;
                        let ex_tt2 = cp.exists_intro(l, tr_ty, pred_tt2, tr_tail_v, cj_tt)?;
                        let ok2 = cp.conj(l, h_vrep, ex_tt2)?;
                        let or_br2 = cp.or_intro_l(l, ok2, fc_br2_tm)?;
                        let cj_wn = cp.conj(l, h_hstep, or_br2)?;
                        let ex_wn2 = cp.exists_intro(l, w, pred_wn2, wn_v, cj_wn)?;
                        let ex_rep2 = cp.exists_intro(l, p, pred_rep2, rep_v, ex_wn2)?;
                        let body2 = cp.conj(l, h_vreq, ex_rep2)?;
                        let d2_step = cp.eq_mp_rev(t2, body2)?;
                        let or2 = cp.or_intro_l(l, d2_step, cr2)?;
                        let ex2_s = cp.eq_mp_rev(u2, or2)?;
                        let cj_g = cp.conj(l, ex2_s, h_rout)?;
                        let g_ih = cp.exists_intro(l, s2, pred_goal, x2_out, cj_g)?;
                        let g_tt = cp.exists_elim(l, ih_res, 69, s2, g_ih)?;
                        cp.exists_elim(l, h_ex_tt, 67, tr_ty, g_tt)?
                    };

                    // Sub-branch 1b-ii: fc_br1
                    let br_fc = {
                        let h_fc = cp.assume(fc_br1_tm);
                        let h_nvrep = cp.conj_l(l, h_fc)?;
                        let h_ex_fe = cp.conj_r(l, h_fc)?;
                        let h_fe = cp.assume(fe_conj_tm);
                        let eq_tr = cp.conj_l(l, h_fe)?;
                        let rest_fe = cp.conj_r(l, h_fe)?;
                        let eq_tag = cp.conj_l(l, rest_fe)?;
                        let eq_sw = cp.conj_r(l, rest_fe)?;
                        let eq_x1 = cp.conj_l(l, eq_sw)?;
                        let eq_w = cp.conj_r(l, eq_sw)?;

                        let (u2, _d2, cr2, fr2, fq2, ft2, ff2) = build_u2_parts(cp, x2)?;
                        let rw2 = rewrite_sr_case(cp, s2, sr2_eq, fr2, fq2, ft2, ff2)?;
                        let red2 = use_step_res_case_req(cp, step_res_case_req, s2, q, r, b, s2n, qv_c, fr2, fq2, ft2, ff2)?;
                        let b2 = cp.beta_reduce_n(fq2, &[s2n, qv_c])?;
                        let t2 = cp.trans_chain(&[rw2, red2, b2])?;

                        let (pred_fe2, ok_br2_tm, pred_wn2, pred_rep2) = {
                            let a = cp.arena_mut();
                            let b8 = ty_bv8(a);
                            let dom_tag = a.mk_const(C_FAIL_TRACE_DOMAIN_TAG, Vec::new());
                            let nil_tr = mk_nil(a, ev_ty);
                            let eq_s2 = a.mk_eq_typed(s2, x2, x2);
                            let eq_w2 = a.mk_eq_typed(w, w_out, wv);
                            let eq_sw2 = mk_c_and(a, eq_s2, eq_w2);
                            let fe_b = a.mk_fvar(46, fe);
                            let c_efc = a.mk_const(C_EV_FAIL_CLOSED, vec![q, p, r]);
                            let ev_fc_b = mk_app2(a, c_efc, fe_b, dom_tag);
                            let c_ft = a.mk_const(C_FAIL_REQ_TAG, Vec::new());
                            let fev_tag_b = a.mk_app(c_ft, fe_b);
                            let c_tg = a.mk_const(C_SIG_TAG_OF, vec![q, p]);
                            let sig_tag = a.mk_app(c_tg, sig);
                            let req_tag = a.mk_app(sig_tag, qv_c);
                            let fc_tr = mk_cons(a, ev_ty, ev_fc_b, nil_tr);
                            let eq_fc_tr = a.mk_eq_typed(tr_ty, tr, fc_tr);
                            let eq_fc_tg = a.mk_eq_typed(b8, fev_tag_b, req_tag);
                            let fc_in = mk_c_and(a, eq_fc_tg, eq_sw2);
                            let fc_all = mk_c_and(a, eq_fc_tr, fc_in);
                            let pred_fe2 = mk_lam(a, 46, fe, fc_all);

                            let ok_br2_tm = mk_ok2_for(a, x2, rep_v, wn_v);
                            let fc_br2_v = mk_fc2_for(a, x2, rep_v);

                            let c_hs = a.mk_const(C_HANDLER_STEP, vec![w, q, p]);
                            let h_step = a.mk_app(c_hs, h);
                            let wn_b = a.mk_fvar(44, w);
                            let hs_wn = mk_app_many(a, h_step, &[wv, qv_c, rep_v, wn_b]);
                            let ok_wn = mk_ok2_for(a, x2, rep_v, wn_b);
                            let or_wn = mk_c_or(a, ok_wn, fc_br2_v);
                            let c_wn = mk_c_and(a, hs_wn, or_wn);
                            let pred_wn2 = mk_lam(a, 44, w, c_wn);

                            let rep_b = a.mk_fvar(43, p);
                            let hs_rb = mk_app_many(a, h_step, &[wv, qv_c, rep_b, wn_b]);
                            let ok_rb = mk_ok2_for(a, x2, rep_b, wn_b);
                            let fc_rb = mk_fc2_for(a, x2, rep_b);
                            let or_rb = mk_c_or(a, ok_rb, fc_rb);
                            let c_rb = mk_c_and(a, hs_rb, or_rb);
                            let ex_rb = mk_c_exists(a, 44, w, c_rb);
                            let pred_rep2 = mk_lam(a, 43, p, ex_rb);
                            (pred_fe2, ok_br2_tm, pred_wn2, pred_rep2)
                        };
                        let r_x2 = cp.refl(x2)?;
                        let sw2 = cp.conj(l, r_x2, eq_w)?;
                        let tg_sw = cp.conj(l, eq_tag, sw2)?;
                        let fe2_inner = cp.conj(l, eq_tr, tg_sw)?;
                        let ex_fe2 = cp.exists_intro(l, fe, pred_fe2, fev_v, fe2_inner)?;
                        let fc2 = cp.conj(l, h_nvrep, ex_fe2)?;
                        let or_br2 = cp.or_intro_r(l, ok_br2_tm, fc2)?;
                        let cj_wn = cp.conj(l, h_hstep, or_br2)?;
                        let ex_wn2 = cp.exists_intro(l, w, pred_wn2, wn_v, cj_wn)?;
                        let ex_rep2 = cp.exists_intro(l, p, pred_rep2, rep_v, ex_wn2)?;
                        let body2 = cp.conj(l, h_vreq, ex_rep2)?;
                        let d2_step = cp.eq_mp_rev(t2, body2)?;
                        let or2 = cp.or_intro_l(l, d2_step, cr2)?;
                        let ex2_s = cp.eq_mp_rev(u2, or2)?;
                        let r_out = {
                            let ctx = {
                                let a = cp.arena_mut();
                                let v = a.mk_fvar(90, s1);
                                let app = mk_app2(a, rs, v, x2);
                                mk_lam(a, 90, s1, app)
                            };
                            let rw_r = cp.rewrite_ctx(ctx, eq_x1)?;
                            cp.eq_mp_rev(rw_r, h_r)?
                        };
                        let cj_g = cp.conj(l, ex2_s, r_out)?;
                        let g_fe = cp.exists_intro(l, s2, pred_goal, x2, cj_g)?;
                        cp.exists_elim(l, h_ex_fe, 68, fe, g_fe)?
                    };

                    let _ = vrep_tm;
                    let g_or = or_elim_disch(cp, l, h_or_br, ok_br1_tm, br_ok, fc_br1_tm, br_fc)?;
                    let g_wn = cp.exists_elim(l, h_ex_wn, 66, w, g_or)?;
                    let g_rep = cp.exists_elim(l, h_ex_rep, 65, p, g_wn)?;
                    let g_s2n = cp.exists_elim(l, h_sim_ex, 64, s2, g_rep)?;
                    let g_q = cp.exists_elim(l, h_ex_q, 62, q, g_s2n)?;
                    cp.exists_elim(l, h_ex_s, 61, s1, g_q)?
                };

                // Case 1c: StepTau
                let c_tau = {
                    let h_ex = cp.assume(ex_tau_tm);
                    let h_eq = cp.assume(eq_tau_tm);
                    let rw1 = rewrite_sr_case(cp, s1, h_eq, fr1, fq1, ft1, ff1)?;
                    let red1 = use_step_res_case_tau(cp, step_res_case_tau, s1, q, r, b, sv_c, fr1, fq1, ft1, ff1)?;
                    let b1 = cp.beta(ft1, sv_c)?;
                    let t1 = cp.trans_chain(&[rw1, red1, b1])?;
                    let h_rec1 = cp.eq_mp(t1, h_d1)?;

                    let rw_sim = rewrite_sr_case(cp, s1, h_eq, sfr, sfq, sft, sff)?;
                    let red_sim = use_step_res_case_tau(cp, step_res_case_tau, s1, q, r, b, sv_c, sfr, sfq, sft, sff)?;
                    let b_sim = cp.beta(sft, sv_c)?;
                    let t_sim = cp.trans_chain(&[rw_sim, red_sim, b_sim])?;
                    let h_sim_ex = cp.eq_mp(t_sim, sim_step_ok)?;

                    let s2n = cp.arena_mut().mk_fvar(64, s2);
                    let sim_conj_tm = {
                        let a = cp.arena_mut();
                        let sr2_ty = ty_step_res(a, s2, q, r);
                        let c_t2 = a.mk_const(C_STEP_TAU, vec![s2, q, r]);
                        let a_t2 = a.mk_app(c_t2, s2n);
                        let eq = a.mk_eq_typed(sr2_ty, sr2, a_t2);
                        let rn = mk_app2(a, rs, sv_c, s2n);
                        mk_c_and(a, eq, rn)
                    };
                    let h_sim_c = cp.assume(sim_conj_tm);
                    let sr2_eq = cp.conj_l(l, h_sim_c)?;
                    let r_sn = cp.conj_r(l, h_sim_c)?;

                    let none_p = mk_none(cp.arena_mut(), p);
                    let ih_inst = cp.forall_elim_many(l, h_ih, &[sv_c, s2n, none_p, wv, tr, x1_out, w_out])?;
                    let ih_1 = cp.mp(l, ih_inst, r_sn)?;
                    let ih_res = cp.mp(l, ih_1, h_rec1)?;
                    let x2_out = cp.arena_mut().mk_fvar(69, s2);
                    let ih_body_tm = {
                        let a = cp.arena_mut();
                        let c2 = a.mk_const(C_ITREE_EXEC, vec![s2, q, p, r, w]);
                        let ex2_rec = mk_app_many(a, c2, &[sig, h, m2, f_var, s2n, none_p, wv, tr, x2_out, w_out]);
                        let ro = mk_app2(a, rs, x1_out, x2_out);
                        mk_c_and(a, ex2_rec, ro)
                    };
                    let h_ih_b = cp.assume(ih_body_tm);
                    let h_rec2 = cp.conj_l(l, h_ih_b)?;
                    let h_rout = cp.conj_r(l, h_ih_b)?;

                    let (u2, _d2, cr2, fr2, fq2, ft2, ff2) = build_u2_parts(cp, x2_out)?;
                    let rw2 = rewrite_sr_case(cp, s2, sr2_eq, fr2, fq2, ft2, ff2)?;
                    let red2 = use_step_res_case_tau(cp, step_res_case_tau, s2, q, r, b, s2n, fr2, fq2, ft2, ff2)?;
                    let b2 = cp.beta(ft2, s2n)?;
                    let t2 = cp.trans_chain(&[rw2, red2, b2])?;
                    let d2_step = cp.eq_mp_rev(t2, h_rec2)?;
                    let or2 = cp.or_intro_l(l, d2_step, cr2)?;
                    let ex2_s = cp.eq_mp_rev(u2, or2)?;
                    let cj = cp.conj(l, ex2_s, h_rout)?;
                    let g_ih = cp.exists_intro(l, s2, pred_goal, x2_out, cj)?;
                    let g_s2n = cp.exists_elim(l, ih_res, 69, s2, g_ih)?;
                    let g_sim = cp.exists_elim(l, h_sim_ex, 64, s2, g_s2n)?;
                    cp.exists_elim(l, h_ex, 61, s1, g_sim)?
                };

                // Case 1d: StepFault
                let c_flt = {
                    let h_ex = cp.assume(ex_flt_tm);
                    let h_eq = cp.assume(eq_flt_tm);
                    let rw1 = rewrite_sr_case(cp, s1, h_eq, fr1, fq1, ft1, ff1)?;
                    let red1 = use_step_res_case_fault(cp, step_res_case_fault, s1, q, r, b, ev_c, fr1, fq1, ft1, ff1)?;
                    let b1 = cp.beta(ff1, ev_c)?;
                    let t1 = cp.trans_chain(&[rw1, red1, b1])?;
                    let h_body1 = cp.eq_mp(t1, h_d1)?;
                    let eq_tr = cp.conj_l(l, h_body1)?;
                    let eq_sw = cp.conj_r(l, h_body1)?;
                    let eq_x1 = cp.conj_l(l, eq_sw)?;
                    let eq_w = cp.conj_r(l, eq_sw)?;

                    let rw_sim = rewrite_sr_case(cp, s1, h_eq, sfr, sfq, sft, sff)?;
                    let red_sim = use_step_res_case_fault(cp, step_res_case_fault, s1, q, r, b, ev_c, sfr, sfq, sft, sff)?;
                    let b_sim = cp.beta(sff, ev_c)?;
                    let t_sim = cp.trans_chain(&[rw_sim, red_sim, b_sim])?;
                    let sr2_eq = cp.eq_mp(t_sim, sim_step_ok)?;

                    let (u2, _d2, cr2, fr2, fq2, ft2, ff2) = build_u2_parts(cp, x2)?;
                    let rw2 = rewrite_sr_case(cp, s2, sr2_eq, fr2, fq2, ft2, ff2)?;
                    let red2 = use_step_res_case_fault(cp, step_res_case_fault, s2, q, r, b, ev_c, fr2, fq2, ft2, ff2)?;
                    let b2 = cp.beta(ff2, ev_c)?;
                    let t2 = cp.trans_chain(&[rw2, red2, b2])?;
                    let r_x2 = cp.refl(x2)?;
                    let sw2 = cp.conj(l, r_x2, eq_w)?;
                    let body2 = cp.conj(l, eq_tr, sw2)?;
                    let d2_step = cp.eq_mp_rev(t2, body2)?;
                    let or2 = cp.or_intro_l(l, d2_step, cr2)?;
                    let ex2_s = cp.eq_mp_rev(u2, or2)?;
                    let r_out = {
                        let ctx = {
                            let a = cp.arena_mut();
                            let v = a.mk_fvar(90, s1);
                            let app = mk_app2(a, rs, v, x2);
                            mk_lam(a, 90, s1, app)
                        };
                        let rw_r = cp.rewrite_ctx(ctx, eq_x1)?;
                        cp.eq_mp_rev(rw_r, h_r)?
                    };
                    let cj = cp.conj(l, ex2_s, r_out)?;
                    let g = cp.exists_intro(l, s2, pred_goal, x2, cj)?;
                    cp.exists_elim(l, h_ex, 63, fe, g)?
                };

                let a_dtf = cp.assume(d_tf_tm);
                let d_tf = or_elim_disch(cp, l, a_dtf, ex_tau_tm, c_tau, ex_flt_tm, c_flt)?;
                let a_drtf = cp.assume(d_rtf_tm);
                let d_rtf = or_elim_disch(cp, l, a_drtf, ex_req_tm, c_req, d_tf_tm, d_tf)?;
                or_elim_disch(cp, l, sr1_cases, ex_ret_tm, c_ret, d_rtf_tm, d_rtf)?
            };

            // Branch 2: cl_cr1
            let br_crash = {
                let h_cr = cp.assume(cl_cr1);
                let h_p_none = cp.conj_l(l, h_cr)?;
                let h_ex_wc = cp.conj_r(l, h_cr)?;
                let wc_v = cp.arena_mut().mk_fvar(70, w);
                let trc_v = cp.arena_mut().mk_fvar(71, tr_ty);
                let (rec_x1, rec_x2, none_p, trc_conj_tm, ex_trc_tm) = {
                    let a = cp.arena_mut();
                    let cr1 = a.mk_const(C_ITREE_RECOVER, vec![s1, q, p, r]);
                    let mr1 = a.mk_app(cr1, m1);
                    let rec_x1 = a.mk_app(mr1, x1);
                    let cr2 = a.mk_const(C_ITREE_RECOVER, vec![s2, q, p, r]);
                    let mr2 = a.mk_app(cr2, m2);
                    let rec_x2 = a.mk_app(mr2, x2);
                    let none_p = mk_none(a, p);
                    let c_hc = a.mk_const(C_HANDLER_CRASH, vec![w, q, p]);
                    let h_crash = a.mk_app(c_hc, h);
                    let ev_cr = a.mk_const(C_EV_CRASH, vec![q, p, r]);
                    let c_ex1 = a.mk_const(C_ITREE_EXEC, vec![s1, q, p, r, w]);
                    let ex1_c = mk_app_many(a, c_ex1, &[sig, h, m1, f_var, rec_x1, none_p, wc_v, trc_v, x1_out, w_out]);
                    let hc_app = mk_app2(a, h_crash, wv, wc_v);
                    let cr_tr = mk_cons(a, ev_ty, ev_cr, trc_v);
                    let eq_cr = a.mk_eq_typed(tr_ty, tr, cr_tr);
                    let in_c = mk_c_and(a, eq_cr, ex1_c);
                    let trc_conj_tm = mk_c_and(a, hc_app, in_c);
                    let ex_trc_tm = mk_c_exists(a, 71, tr_ty, trc_conj_tm);
                    (rec_x1, rec_x2, none_p, trc_conj_tm, ex_trc_tm)
                };
                let h_ex_trc = cp.assume(ex_trc_tm);
                let h_trc = cp.assume(trc_conj_tm);
                let h_hcrash = cp.conj_l(l, h_trc)?;
                let h_tr_and_rec = cp.conj_r(l, h_trc)?;
                let eq_tr = cp.conj_l(l, h_tr_and_rec)?;
                let h_rec1 = cp.conj_r(l, h_tr_and_rec)?;

                let ih_inst = cp.forall_elim_many(l, h_ih, &[rec_x1, rec_x2, none_p, wc_v, trc_v, x1_out, w_out])?;
                let ih_1 = cp.mp(l, ih_inst, sim_rec_ok)?;
                let ih_res = cp.mp(l, ih_1, h_rec1)?;
                let x2_out = cp.arena_mut().mk_fvar(72, s2);
                let ih_body_tm = {
                    let a = cp.arena_mut();
                    let c2 = a.mk_const(C_ITREE_EXEC, vec![s2, q, p, r, w]);
                    let ex2_c = mk_app_many(a, c2, &[sig, h, m2, f_var, rec_x2, none_p, wc_v, trc_v, x2_out, w_out]);
                    let ro = mk_app2(a, rs, x1_out, x2_out);
                    mk_c_and(a, ex2_c, ro)
                };
                let h_ih_b = cp.assume(ih_body_tm);
                let h_rec2 = cp.conj_l(l, h_ih_b)?;
                let h_rout = cp.conj_r(l, h_ih_b)?;

                let (u2, d2_tm, _cr2, _, _, _, _) = build_u2_parts(cp, x2_out)?;
                let (pred_trc2, pred_wc2) = {
                    let a = cp.arena_mut();
                    let c_hc = a.mk_const(C_HANDLER_CRASH, vec![w, q, p]);
                    let h_crash = a.mk_app(c_hc, h);
                    let ev_cr = a.mk_const(C_EV_CRASH, vec![q, p, r]);
                    let tb = a.mk_fvar(49, tr_ty);
                    let c2 = a.mk_const(C_ITREE_EXEC, vec![s2, q, p, r, w]);
                    let ex2_tb = mk_app_many(a, c2, &[sig, h, m2, f_var, rec_x2, none_p, wc_v, tb, x2_out, w_out]);
                    let hc_v = mk_app2(a, h_crash, wv, wc_v);
                    let cr_tb = mk_cons(a, ev_ty, ev_cr, tb);
                    let eq_tb = a.mk_eq_typed(tr_ty, tr, cr_tb);
                    let in_tb = mk_c_and(a, eq_tb, ex2_tb);
                    let c_tb = mk_c_and(a, hc_v, in_tb);
                    let pred_trc2 = mk_lam(a, 49, tr_ty, c_tb);

                    let wb = a.mk_fvar(48, w);
                    let ex2_wb = mk_app_many(a, c2, &[sig, h, m2, f_var, rec_x2, none_p, wb, tb, x2_out, w_out]);
                    let hc_wb = mk_app2(a, h_crash, wv, wb);
                    let in_wb = mk_c_and(a, eq_tb, ex2_wb);
                    let c_wb = mk_c_and(a, hc_wb, in_wb);
                    let ex_wb = mk_c_exists(a, 49, tr_ty, c_wb);
                    let pred_wc2 = mk_lam(a, 48, w, ex_wb);
                    (pred_trc2, pred_wc2)
                };
                let tr_rec2 = cp.conj(l, eq_tr, h_rec2)?;
                let hc_tr2 = cp.conj(l, h_hcrash, tr_rec2)?;
                let ex_trc2 = cp.exists_intro(l, tr_ty, pred_trc2, trc_v, hc_tr2)?;
                let ex_wc2 = cp.exists_intro(l, w, pred_wc2, wc_v, ex_trc2)?;
                let cr2_s = cp.conj(l, h_p_none, ex_wc2)?;
                let or2 = cp.or_intro_r(l, d2_tm, cr2_s)?;
                let ex2_s = cp.eq_mp_rev(u2, or2)?;
                let cj_g = cp.conj(l, ex2_s, h_rout)?;
                let g_ih = cp.exists_intro(l, s2, pred_goal, x2_out, cj_g)?;
                let g_trc = cp.exists_elim(l, ih_res, 72, s2, g_ih)?;
                let g_wc = cp.exists_elim(l, h_ex_trc, 71, tr_ty, g_trc)?;
                cp.exists_elim(l, h_ex_wc, 70, w, g_wc)?
            };

            let goal_suc = or_elim_disch(cp, l, dis1, step_d1, br_step, cl_cr1, br_crash)?;
            let d = cp.disch_many(l, &[r_x, ex1_s], goal_suc)?;
            let fa = cp.forall_intro_many(
                l,
                &[(10, s1), (11, s2), (12, opt_p), (13, w), (14, tr_ty), (15, s1), (16, w)],
                d,
            )?;
            let b_sf = cp.beta(pred_f, sf)?;
            let p_sf = cp.eq_mp_rev(b_sf, fa)?;
            let imp = cp.disch(l, pf_tm, p_sf)?;
            cp.forall_intro(l, 5, nat, imp)?
        };

        let ind_all = cp.nat_ind(&pc.na.nl, pred_f, base_step, ind_step)?;
        let res_f = cp.forall_elim(l, ind_all, f_var)?;
        let fa_f = cp.forall_intro(l, 5, nat, res_f)?;
        cp.disch(l, fwd_sim_tm, fa_f)
    })?;

    // 2. itree_sim_implies_trace_refines
    let itree_sim_implies_trace_refines = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s1, s2, q, p, r, w, sig, h, rs, m1, m2, wv, nat, opt_p, tr_ty, tr, fwd_sim_tm, t1_tm) = {
            let a = cp.arena_mut();
            let s1 = a.ty_var(0);
            let s2 = a.ty_var(1);
            let q = a.ty_var(2);
            let p = a.ty_var(3);
            let r = a.ty_var(4);
            let w = a.ty_var(5);
            let b = a.ty_bool();
            let nat = ty_nat(a);
            let opt_p = ty_option(a, p);
            let tr_ty = ty_trace(a, q, p, r);
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let rs_ty = ty_fun_many(a, &[s1, s2], b);
            let m1_ty = ty_itree(a, s1, q, p, r);
            let m2_ty = ty_itree(a, s2, q, p, r);
            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let rs = a.mk_fvar(2, rs_ty);
            let m1 = a.mk_fvar(3, m1_ty);
            let m2 = a.mk_fvar(4, m2_ty);
            let wv = a.mk_fvar(5, w);
            let tr = a.mk_fvar(10, tr_ty);
            let c_fs = a.mk_const(C_ITREE_FWD_SIM, vec![s1, s2, q, p, r]);
            let fwd_sim_tm = mk_app3(a, c_fs, rs, m1, m2);
            let c_t1 = a.mk_const(C_ITREE_TRACE_OF, vec![s1, q, p, r, w]);
            let t1_tm = mk_app_many(a, c_t1, &[sig, h, m1, wv, tr]);
            (s1, s2, q, p, r, w, sig, h, rs, m1, m2, wv, nat, opt_p, tr_ty, tr, fwd_sim_tm, t1_tm)
        };
        let h_sim = cp.assume(fwd_sim_tm);
        let u_sim = use_itree_fwd_sim_unfold(cp, itree_fwd_sim_unfold, s1, s2, q, p, r, rs, m1, m2)?;
        let h_sim_u = cp.eq_mp(u_sim, h_sim)?;
        let r_init = cp.conj_l(l, h_sim_u)?;

        let sim_exec_step = {
            let concl = {
                let a = cp.arena_mut();
                let x1 = a.mk_fvar(10, s1);
                let x2 = a.mk_fvar(11, s2);
                let prep = a.mk_fvar(12, opt_p);
                let w_v = a.mk_fvar(13, w);
                let tr_v = a.mk_fvar(14, tr_ty);
                let x1_o = a.mk_fvar(15, s1);
                let w_o = a.mk_fvar(16, w);
                let x2_o = a.mk_fvar(17, s2);
                let fv = a.mk_fvar(5, nat);
                let c1 = a.mk_const(C_ITREE_EXEC, vec![s1, q, p, r, w]);
                let ex1 = mk_app_many(a, c1, &[sig, h, m1, fv, x1, prep, w_v, tr_v, x1_o, w_o]);
                let c2 = a.mk_const(C_ITREE_EXEC, vec![s2, q, p, r, w]);
                let ex2 = mk_app_many(a, c2, &[sig, h, m2, fv, x2, prep, w_v, tr_v, x2_o, w_o]);
                let rx = mk_app2(a, rs, x1, x2);
                let ro = mk_app2(a, rs, x1_o, x2_o);
                let cj = mk_c_and(a, ex2, ro);
                let ex = mk_c_exists(a, 17, s2, cj);
                let i2 = mk_c_imp(a, ex1, ex);
                let mut inner = mk_c_imp(a, rx, i2);
                for &(vid, vty) in [
                    (16, w),
                    (15, s1),
                    (14, tr_ty),
                    (13, w),
                    (12, opt_p),
                    (11, s2),
                    (10, s1),
                    (5, nat),
                ]
                .iter()
                {
                    inner = mk_c_forall(a, vid, vty, inner);
                }
                mk_c_imp(a, fwd_sim_tm, inner)
            };
            let lem = cp.use_lemma(itree_sim_exec, concl, vec![], vec![])?;
            cp.mp(l, lem, h_sim)?
        };

        let u_t1 = use_itree_trace_of_unfold(cp, itree_trace_of_unfold, s1, q, p, r, w, sig, h, m1, wv, tr)?;
        let u_t2 = use_itree_trace_of_unfold(cp, itree_trace_of_unfold, s2, q, p, r, w, sig, h, m2, wv, tr)?;
        let a_t1 = cp.assume(t1_tm);
        let h_ex_f = cp.eq_mp(u_t1, a_t1)?;
        let fv = cp.arena_mut().mk_fvar(20, nat);
        let s1o = cp.arena_mut().mk_fvar(21, s1);
        let wo = cp.arena_mut().mk_fvar(22, w);
        let (init1, init2, none_p, ex1_tm, ex_w_tm, ex_s_tm) = {
            let a = cp.arena_mut();
            let ci1 = a.mk_const(C_ITREE_INIT, vec![s1, q, p, r]);
            let init1 = a.mk_app(ci1, m1);
            let ci2 = a.mk_const(C_ITREE_INIT, vec![s2, q, p, r]);
            let init2 = a.mk_app(ci2, m2);
            let none_p = mk_none(a, p);
            let c1 = a.mk_const(C_ITREE_EXEC, vec![s1, q, p, r, w]);
            let ex1_tm = mk_app_many(a, c1, &[sig, h, m1, fv, init1, none_p, wv, tr, s1o, wo]);
            let ex_w_tm = mk_c_exists(a, 22, w, ex1_tm);
            let ex_s_tm = mk_c_exists(a, 21, s1, ex_w_tm);
            (init1, init2, none_p, ex1_tm, ex_w_tm, ex_s_tm)
        };
        let h_ex_s = cp.assume(ex_s_tm);
        let h_ex_w = cp.assume(ex_w_tm);
        let h_ex1 = cp.assume(ex1_tm);
        let inst = cp.forall_elim_many(l, sim_exec_step, &[fv, init1, init2, none_p, wv, tr, s1o, wo])?;
        let i1 = cp.mp(l, inst, r_init)?;
        let res = cp.mp(l, i1, h_ex1)?;
        let s2o = cp.arena_mut().mk_fvar(23, s2);
        let res_b_tm = {
            let a = cp.arena_mut();
            let c2 = a.mk_const(C_ITREE_EXEC, vec![s2, q, p, r, w]);
            let ex2 = mk_app_many(a, c2, &[sig, h, m2, fv, init2, none_p, wv, tr, s2o, wo]);
            let ro = mk_app2(a, rs, s1o, s2o);
            mk_c_and(a, ex2, ro)
        };
        let a_res_b = cp.assume(res_b_tm);
        let h_ex2 = cp.conj_l(l, a_res_b)?;
        let (pw2, ps2, pf2) = {
            let a = cp.arena_mut();
            let wb = a.mk_fvar(12, w);
            let sb = a.mk_fvar(11, s2);
            let fb = a.mk_fvar(10, nat);
            let c2 = a.mk_const(C_ITREE_EXEC, vec![s2, q, p, r, w]);
            let ew = mk_app_many(a, c2, &[sig, h, m2, fv, init2, none_p, wv, tr, s2o, wb]);
            let pw2 = mk_lam(a, 12, w, ew);
            let es = mk_app_many(a, c2, &[sig, h, m2, fv, init2, none_p, wv, tr, sb, wb]);
            let ex_es = mk_c_exists(a, 12, w, es);
            let ps2 = mk_lam(a, 11, s2, ex_es);
            let ef = mk_app_many(a, c2, &[sig, h, m2, fb, init2, none_p, wv, tr, sb, wb]);
            let ex_ef1 = mk_c_exists(a, 12, w, ef);
            let ex_ef2 = mk_c_exists(a, 11, s2, ex_ef1);
            let pf2 = mk_lam(a, 10, nat, ex_ef2);
            (pw2, ps2, pf2)
        };
        let g_w = cp.exists_intro(l, w, pw2, wo, h_ex2)?;
        let g_s = cp.exists_intro(l, s2, ps2, s2o, g_w)?;
        let g_f = cp.exists_intro(l, nat, pf2, fv, g_s)?;
        let g_t2 = cp.eq_mp_rev(u_t2, g_f)?;
        let g1 = cp.exists_elim(l, res, 23, s2, g_t2)?;
        let g2 = cp.exists_elim(l, h_ex_w, 22, w, g1)?;
        let g3 = cp.exists_elim(l, h_ex_s, 21, s1, g2)?;
        let g4 = cp.exists_elim(l, h_ex_f, 20, nat, g3)?;
        let imp = cp.disch(l, t1_tm, g4)?;
        let fa = cp.forall_intro(l, 10, tr_ty, imp)?;
        let u_ref = use_itree_refines_unfold(cp, itree_refines_unfold, s1, s2, q, p, r, w, sig, h, m1, m2, wv)?;
        let ref_g = cp.eq_mp_rev(u_ref, fa)?;
        cp.disch(l, fwd_sim_tm, ref_g)
    })?;

    Ok((itree_sim_exec, itree_sim_implies_trace_refines))
}


// ============================================================================
// Step 3: Cross-OS Handler Portability, ClosedEffects & FailClosedExternal
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn admit_handler_composition_theorems(
    core: &mut Core,
    pc: &ProofCombinatorHashes,
    step_res_case_ret: Hash,
    step_res_case_req: Hash,
    step_res_case_tau: Hash,
    step_res_case_fault: Hash,
    step_res_cases: Hash,
    itree_exec_zero: Hash,
    itree_exec_suc: Hash,
    handler_simulates_unfold: Hash,
    itree_trace_of_unfold: Hash,
    itree_safe_unfold: Hash,
) -> Result<(Hash, Hash), CombError> {
    let l: &LogicHashes = &pc.na.nl.logic;

    // 1. itree_handler_sim_exec:
    //    HandlerSimulates R H_os H_abs ==>
    //      ∀ fuel s prep w_os w_abs tr s' w_os'.
    //        R w_os w_abs ==>
    //        ITreeExec sig H_os M fuel s prep w_os tr s' w_os' ==>
    //        ∃ w_abs'. ITreeExec sig H_abs M fuel s prep w_abs tr s' w_abs' ∧ R w_os' w_abs'
    let itree_handler_sim_exec = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s, q, p, r, w_os, w_abs, sig, rw, h_os, h_abs, m, nat, opt_p, ev_ty, tr_ty, fe, b) = {
            let a = cp.arena_mut();
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let w_os = a.ty_var(4);
            let w_abs = a.ty_var(5);
            let b = a.ty_bool();
            let nat = ty_nat(a);
            let opt_p = ty_option(a, p);
            let ev_ty = ty_trace_event(a, q, p, r);
            let tr_ty = ty_list(a, ev_ty);
            let fe = ty_fail_event(a);
            let sig_ty = ty_eff_sig(a, q, p);
            let rw_ty = ty_fun_many(a, &[w_os, w_abs], b);
            let h_os_ty = ty_handler(a, w_os, q, p);
            let h_abs_ty = ty_handler(a, w_abs, q, p);
            let m_ty = ty_itree(a, s, q, p, r);
            let sig = a.mk_fvar(0, sig_ty);
            let rw = a.mk_fvar(1, rw_ty);
            let h_os = a.mk_fvar(2, h_os_ty);
            let h_abs = a.mk_fvar(3, h_abs_ty);
            let m = a.mk_fvar(4, m_ty);
            (s, q, p, r, w_os, w_abs, sig, rw, h_os, h_abs, m, nat, opt_p, ev_ty, tr_ty, fe, b)
        };

        let hsim_tm = {
            let a = cp.arena_mut();
            let c = a.mk_const(C_HANDLER_SIMULATES, vec![w_os, w_abs, q, p]);
            mk_app3(a, c, rw, h_os, h_abs)
        };

        let hsim_unfolded = {
            let concl = {
                let a = cp.arena_mut();
                let v0 = a.ty_var(0);
                let v1 = a.ty_var(1);
                let v2 = a.ty_var(2);
                let v3 = a.ty_var(3);
                let rw_ty = ty_fun_many(a, &[v0, v1], b);
                let ho_ty = ty_handler(a, v0, v2, v3);
                let ha_ty = ty_handler(a, v1, v2, v3);
                let x0 = a.mk_fvar(0, rw_ty);
                let x1 = a.mk_fvar(1, ho_ty);
                let x2 = a.mk_fvar(2, ha_ty);
                let c_hs = a.mk_const(C_HANDLER_SIMULATES, vec![v0, v1, v2, v3]);
                let lhs = mk_app3(a, c_hs, x0, x1, x2);
                let wo = a.mk_fvar(10, v0);
                let wa = a.mk_fvar(11, v1);
                let req = a.mk_fvar(12, v2);
                let rep = a.mk_fvar(13, v3);
                let wo2 = a.mk_fvar(14, v0);
                let wa2 = a.mk_fvar(15, v1);
                let c_os_s = a.mk_const(C_HANDLER_STEP, vec![v0, v2, v3]);
                let os_s = a.mk_app(c_os_s, x1);
                let c_ab_s = a.mk_const(C_HANDLER_STEP, vec![v1, v2, v3]);
                let ab_s = a.mk_app(c_ab_s, x2);
                let c_os_c = a.mk_const(C_HANDLER_CRASH, vec![v0, v2, v3]);
                let os_c = a.mk_app(c_os_c, x1);
                let c_ab_c = a.mk_const(C_HANDLER_CRASH, vec![v1, v2, v3]);
                let ab_c = a.mk_app(c_ab_c, x2);
                let os_sa = mk_app_many(a, os_s, &[wo, req, rep, wo2]);
                let ab_sa = mk_app_many(a, ab_s, &[wa, req, rep, wa2]);
                let rw2 = mk_app2(a, x0, wo2, wa2);
                let s_cj = mk_c_and(a, ab_sa, rw2);
                let s_ex = mk_c_exists(a, 15, v1, s_cj);
                let s_imp = mk_c_imp(a, os_sa, s_ex);
                let s_f1 = mk_c_forall(a, 14, v0, s_imp);
                let s_f2 = mk_c_forall(a, 13, v3, s_f1);
                let step_cl = mk_c_forall(a, 12, v2, s_f2);
                let os_ca = mk_app2(a, os_c, wo, wo2);
                let ab_ca = mk_app2(a, ab_c, wa, wa2);
                let c_cj = mk_c_and(a, ab_ca, rw2);
                let c_ex = mk_c_exists(a, 15, v1, c_cj);
                let c_imp = mk_c_imp(a, os_ca, c_ex);
                let crash_cl = mk_c_forall(a, 14, v0, c_imp);
                let both = mk_c_and(a, step_cl, crash_cl);
                let r_hyp = mk_app2(a, x0, wo, wa);
                let imp = mk_c_imp(a, r_hyp, both);
                let f_wa = mk_c_forall(a, 11, v1, imp);
                let rhs = mk_c_forall(a, 10, v0, f_wa);
                a.mk_eq_typed(b, lhs, rhs)
            };
            let rw_ty = ty_fun_many(cp.arena_mut(), &[w_os, w_abs], b);
            let ho_ty = ty_handler(cp.arena_mut(), w_os, q, p);
            let ha_ty = ty_handler(cp.arena_mut(), w_abs, q, p);
            let u = cp.use_lemma(
                handler_simulates_unfold,
                concl,
                vec![(0, w_os), (1, w_abs), (2, q), (3, p)],
                vec![(0, rw_ty, rw), (1, ho_ty, h_os), (2, ha_ty, h_abs)],
            )?;
            let a_hsim = cp.assume(hsim_tm);
            cp.eq_mp(u, a_hsim)?
        };

        let mk_p_body = |a: &mut HolArena, f_tm: TermId| -> TermId {
            let st = a.mk_fvar(10, s);
            let prep = a.mk_fvar(11, opt_p);
            let wo = a.mk_fvar(12, w_os);
            let wa = a.mk_fvar(13, w_abs);
            let tr = a.mk_fvar(14, tr_ty);
            let s_out = a.mk_fvar(15, s);
            let wo_out = a.mk_fvar(16, w_os);
            let wa_out = a.mk_fvar(17, w_abs);
            let r_w = mk_app2(a, rw, wo, wa);
            let c_os = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_os]);
            let ex_os = mk_app_many(a, c_os, &[sig, h_os, m, f_tm, st, prep, wo, tr, s_out, wo_out]);
            let c_ab = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_abs]);
            let ex_ab = mk_app_many(a, c_ab, &[sig, h_abs, m, f_tm, st, prep, wa, tr, s_out, wa_out]);
            let r_out = mk_app2(a, rw, wo_out, wa_out);
            let cj = mk_c_and(a, ex_ab, r_out);
            let goal = mk_c_exists(a, 17, w_abs, cj);
            let imp2 = mk_c_imp(a, ex_os, goal);
            let mut res = mk_c_imp(a, r_w, imp2);
            for &(vid, vty) in [
                (16, w_os),
                (15, s),
                (14, tr_ty),
                (13, w_abs),
                (12, w_os),
                (11, opt_p),
                (10, s),
            ]
            .iter()
            {
                res = mk_c_forall(a, vid, vty, res);
            }
            res
        };

        let f_var = cp.arena_mut().mk_fvar(5, nat);
        let pred_f = {
            let body = mk_p_body(cp.arena_mut(), f_var);
            mk_lam(cp.arena_mut(), 5, nat, body)
        };

        // Base case: P(0)
        let base_step = {
            let (st, prep, wo, wa, tr, s_out, wo_out, r_w, ex_os_0) = {
                let a = cp.arena_mut();
                let st = a.mk_fvar(10, s);
                let prep = a.mk_fvar(11, opt_p);
                let wo = a.mk_fvar(12, w_os);
                let wa = a.mk_fvar(13, w_abs);
                let tr = a.mk_fvar(14, tr_ty);
                let s_out = a.mk_fvar(15, s);
                let wo_out = a.mk_fvar(16, w_os);
                let r_w = mk_app2(a, rw, wo, wa);
                let z = mk_nat_zero(a);
                let c_os = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_os]);
                let ex_os_0 = mk_app_many(a, c_os, &[sig, h_os, m, z, st, prep, wo, tr, s_out, wo_out]);
                (st, prep, wo, wa, tr, s_out, wo_out, r_w, ex_os_0)
            };
            let h_r = cp.assume(r_w);
            let h_ex_os = cp.assume(ex_os_0);
            let u1 = use_itree_exec_zero(cp, itree_exec_zero, s, q, p, r, w_os, sig, h_os, m, st, prep, wo, tr, s_out, wo_out)?;
            let c1 = cp.eq_mp(u1, h_ex_os)?;
            let eq_tr = cp.conj_l(l, c1)?;
            let eq_sw = cp.conj_r(l, c1)?;
            let eq_s = cp.conj_l(l, eq_sw)?;
            let eq_wo = cp.conj_r(l, eq_sw)?;
            let r_wa = cp.refl(wa)?;
            let sw2 = cp.conj(l, eq_s, r_wa)?;
            let c2 = cp.conj(l, eq_tr, sw2)?;
            let u2 = use_itree_exec_zero(cp, itree_exec_zero, s, q, p, r, w_abs, sig, h_abs, m, st, prep, wa, tr, s_out, wa)?;
            let h_ex_ab = cp.eq_mp_rev(u2, c2)?;
            let r_out = {
                let ctx = {
                    let a = cp.arena_mut();
                    let v = a.mk_fvar(90, w_os);
                    let app = mk_app2(a, rw, v, wa);
                    mk_lam(a, 90, w_os, app)
                };
                let eq_r = cp.rewrite_ctx(ctx, eq_wo)?;
                cp.eq_mp_rev(eq_r, h_r)?
            };
            let conj = cp.conj(l, h_ex_ab, r_out)?;
            let pred_ex = {
                let a = cp.arena_mut();
                let wa_out = a.mk_fvar(17, w_abs);
                let z = mk_nat_zero(a);
                let c_ab = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_abs]);
                let ex_ab = mk_app_many(a, c_ab, &[sig, h_abs, m, z, st, prep, wa, tr, s_out, wa_out]);
                let ro = mk_app2(a, rw, wo_out, wa_out);
                let cnd = mk_c_and(a, ex_ab, ro);
                mk_lam(a, 17, w_abs, cnd)
            };
            let ex_g = cp.exists_intro(l, w_abs, pred_ex, wa, conj)?;
            let d = cp.disch_many(l, &[r_w, ex_os_0], ex_g)?;
            let fa = cp.forall_intro_many(
                l,
                &[(10, s), (11, opt_p), (12, w_os), (13, w_abs), (14, tr_ty), (15, s), (16, w_os)],
                d,
            )?;
            let z = mk_nat_zero(cp.arena_mut());
            let b_eq = cp.beta(pred_f, z)?;
            cp.eq_mp_rev(b_eq, fa)?
        };

        // Inductive step: P(f) ==> P(Suc f)
        let ind_step = {
            let pf_tm = cp.arena_mut().mk_app(pred_f, f_var);
            let h_pf_raw = cp.assume(pf_tm);
            let b_pf = cp.beta(pred_f, f_var)?;
            let h_ih = cp.eq_mp(b_pf, h_pf_raw)?;

            let (st, prep, wo, wa, tr, s_out, wo_out, r_w, sf, ex_os_s) = {
                let a = cp.arena_mut();
                let st = a.mk_fvar(10, s);
                let prep = a.mk_fvar(11, opt_p);
                let wo = a.mk_fvar(12, w_os);
                let wa = a.mk_fvar(13, w_abs);
                let tr = a.mk_fvar(14, tr_ty);
                let s_out = a.mk_fvar(15, s);
                let wo_out = a.mk_fvar(16, w_os);
                let r_w = mk_app2(a, rw, wo, wa);
                let sf = mk_nat_suc(a, f_var);
                let c_os = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_os]);
                let ex_os_s = mk_app_many(a, c_os, &[sig, h_os, m, sf, st, prep, wo, tr, s_out, wo_out]);
                (st, prep, wo, wa, tr, s_out, wo_out, r_w, sf, ex_os_s)
            };
            let h_r = cp.assume(r_w);
            let h_ex_os = cp.assume(ex_os_s);
            let u1 = use_itree_exec_suc(cp, itree_exec_suc, s, q, p, r, w_os, sig, h_os, m, f_var, st, prep, wo, tr, s_out, wo_out)?;
            let dis1 = cp.eq_mp(u1, h_ex_os)?;

            let hs_el = cp.forall_elim_many(l, hsim_unfolded, &[wo, wa])?;
            let hs_w = cp.mp(l, hs_el, h_r)?;
            let hs_step_all = cp.conj_l(l, hs_w)?;
            let hs_crash_all = cp.conj_r(l, hs_w)?;

            let pred_goal = {
                let a = cp.arena_mut();
                let wa_out = a.mk_fvar(17, w_abs);
                let c_ab = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_abs]);
                let ex_ab = mk_app_many(a, c_ab, &[sig, h_abs, m, sf, st, prep, wa, tr, s_out, wa_out]);
                let ro = mk_app2(a, rw, wo_out, wa_out);
                let cnd = mk_c_and(a, ex_ab, ro);
                mk_lam(a, 17, w_abs, cnd)
            };

            let (step_d1, cl_cr1) = dest_or_term(cp.arena(), dis1.concl)?;
            let cur_sr = {
                let a = cp.arena_mut();
                let cs = a.mk_const(C_ITREE_STEP, vec![s, q, p, r]);
                let ms = a.mk_app(cs, m);
                mk_app2(a, ms, st, prep)
            };
            let (fr1, fq1, ft1, ff1) = extract_step_res_case_branches(cp.arena(), step_d1)?;

            #[allow(clippy::type_complexity)]
            let build_u2_parts = |cp: &mut CombProof<'_>, wa_out_tm: TermId| -> Result<(Step, TermId, TermId, TermId, TermId, TermId, TermId), CombError> {
                let u2 = use_itree_exec_suc(cp, itree_exec_suc, s, q, p, r, w_abs, sig, h_abs, m, f_var, st, prep, wa, tr, s_out, wa_out_tm)?;
                let rhs = match cp.arena().terms.get(u2.concl)?.clone() {
                    holw_core::hol::TermKind::App(_, rhs) => rhs,
                    _ => return Err(CombError::Rule("expected eq in u2")),
                };
                let (d_l, d_r) = dest_or_term(cp.arena(), rhs)?;
                let (fr2, fq2, ft2, ff2) = extract_step_res_case_branches(cp.arena(), d_l)?;
                Ok((u2, d_l, d_r, fr2, fq2, ft2, ff2))
            };

            let rewrite_sr_case = |cp: &mut CombProof<'_>,
                                   eq_sr: Step,
                                   fr_f: TermId,
                                   fq_f: TermId,
                                   ft_f: TermId,
                                   ff_f: TermId|
             -> Result<Step, CombError> {
                let ctx = {
                    let a = cp.arena_mut();
                    let t_sr = ty_step_res(a, s, q, r);
                    let v = a.mk_fvar(95, t_sr);
                    let cc = a.mk_const(C_STEP_RES_CASE, vec![s, q, r, b]);
                    let app = mk_app_many(a, cc, &[v, fr_f, fq_f, ft_f, ff_f]);
                    mk_lam(a, 95, t_sr, app)
                };
                cp.rewrite_ctx(ctx, eq_sr)
            };

            // Branch 1: step_d1
            let br_step = {
                let h_d1 = cp.assume(step_d1);
                let sr_cases = {
                    let concl = {
                        let a = cp.arena_mut();
                        let v0 = a.ty_var(0);
                        let v1 = a.ty_var(1);
                        let v2 = a.ty_var(2);
                        let tres = ty_step_res(a, v0, v1, v2);
                        let vsr = a.mk_fvar(0, tres);
                        let rv = a.mk_fvar(10, v2);
                        let sv = a.mk_fvar(11, v0);
                        let qv = a.mk_fvar(12, v1);
                        let ev = a.mk_fvar(13, fe);
                        let c_ret = a.mk_const(C_STEP_RET, vec![v0, v1, v2]);
                        let c_req = a.mk_const(C_STEP_REQ, vec![v0, v1, v2]);
                        let c_tau = a.mk_const(C_STEP_TAU, vec![v0, v1, v2]);
                        let c_flt = a.mk_const(C_STEP_FAULT, vec![v0, v1, v2]);
                        let a_ret = a.mk_app(c_ret, rv);
                        let a_req = mk_app2(a, c_req, sv, qv);
                        let a_tau = a.mk_app(c_tau, sv);
                        let a_flt = a.mk_app(c_flt, ev);
                        let eq_ret = a.mk_eq_typed(tres, vsr, a_ret);
                        let eq_req = a.mk_eq_typed(tres, vsr, a_req);
                        let eq_tau = a.mk_eq_typed(tres, vsr, a_tau);
                        let eq_flt = a.mk_eq_typed(tres, vsr, a_flt);
                        let e_ret = mk_c_exists(a, 10, v2, eq_ret);
                        let e_req_q = mk_c_exists(a, 12, v1, eq_req);
                        let e_req = mk_c_exists(a, 11, v0, e_req_q);
                        let e_tau = mk_c_exists(a, 11, v0, eq_tau);
                        let e_flt = mk_c_exists(a, 13, fe, eq_flt);
                        let o1 = mk_c_or(a, e_tau, e_flt);
                        let o2 = mk_c_or(a, e_req, o1);
                        mk_c_or(a, e_ret, o2)
                    };
                    let tres = ty_step_res(cp.arena_mut(), s, q, r);
                    cp.use_lemma(step_res_cases, concl, vec![(0, s), (1, q), (2, r)], vec![(0, tres, cur_sr)])?
                };

                let tres = ty_step_res(cp.arena_mut(), s, q, r);
                let (rv_c, sv_c, qv_c, ev_c) = {
                    let a = cp.arena_mut();
                    (a.mk_fvar(60, r), a.mk_fvar(61, s), a.mk_fvar(62, q), a.mk_fvar(63, fe))
                };
                let (eq_ret_tm, eq_req_tm, eq_tau_tm, eq_flt_tm) = {
                    let a = cp.arena_mut();
                    let c_ret = a.mk_const(C_STEP_RET, vec![s, q, r]);
                    let c_req = a.mk_const(C_STEP_REQ, vec![s, q, r]);
                    let c_tau = a.mk_const(C_STEP_TAU, vec![s, q, r]);
                    let c_flt = a.mk_const(C_STEP_FAULT, vec![s, q, r]);
                    let a_ret = a.mk_app(c_ret, rv_c);
                    let a_req = mk_app2(a, c_req, sv_c, qv_c);
                    let a_tau = a.mk_app(c_tau, sv_c);
                    let a_flt = a.mk_app(c_flt, ev_c);
                    (
                        a.mk_eq_typed(tres, cur_sr, a_ret),
                        a.mk_eq_typed(tres, cur_sr, a_req),
                        a.mk_eq_typed(tres, cur_sr, a_tau),
                        a.mk_eq_typed(tres, cur_sr, a_flt),
                    )
                };
                let ex_ret_tm = mk_c_exists(cp.arena_mut(), 60, r, eq_ret_tm);
                let ex_req_q_tm = mk_c_exists(cp.arena_mut(), 62, q, eq_req_tm);
                let ex_req_tm = mk_c_exists(cp.arena_mut(), 61, s, ex_req_q_tm);
                let ex_tau_tm = mk_c_exists(cp.arena_mut(), 61, s, eq_tau_tm);
                let ex_flt_tm = mk_c_exists(cp.arena_mut(), 63, fe, eq_flt_tm);
                let d_tf_tm = mk_c_or(cp.arena_mut(), ex_tau_tm, ex_flt_tm);
                let d_rtf_tm = mk_c_or(cp.arena_mut(), ex_req_tm, d_tf_tm);

                // Case 1a: StepRet
                let c_ret = {
                    let h_ex = cp.assume(ex_ret_tm);
                    let h_eq = cp.assume(eq_ret_tm);
                    let rw1 = rewrite_sr_case(cp, h_eq, fr1, fq1, ft1, ff1)?;
                    let red1 = use_step_res_case_ret(cp, step_res_case_ret, s, q, r, b, rv_c, fr1, fq1, ft1, ff1)?;
                    let b1 = cp.beta(fr1, rv_c)?;
                    let t1 = cp.trans_chain(&[rw1, red1, b1])?;
                    let h_body1 = cp.eq_mp(t1, h_d1)?;
                    let eq_tr = cp.conj_l(l, h_body1)?;
                    let eq_sw = cp.conj_r(l, h_body1)?;
                    let eq_s = cp.conj_l(l, eq_sw)?;
                    let eq_wo = cp.conj_r(l, eq_sw)?;

                    let (u2, _d2, cr2, fr2, fq2, ft2, ff2) = build_u2_parts(cp, wa)?;
                    let rw2 = rewrite_sr_case(cp, h_eq, fr2, fq2, ft2, ff2)?;
                    let red2 = use_step_res_case_ret(cp, step_res_case_ret, s, q, r, b, rv_c, fr2, fq2, ft2, ff2)?;
                    let b2 = cp.beta(fr2, rv_c)?;
                    let t2 = cp.trans_chain(&[rw2, red2, b2])?;
                    let r_wa = cp.refl(wa)?;
                    let sw2 = cp.conj(l, eq_s, r_wa)?;
                    let body2 = cp.conj(l, eq_tr, sw2)?;
                    let d2_step = cp.eq_mp_rev(t2, body2)?;
                    let or2 = cp.or_intro_l(l, d2_step, cr2)?;
                    let ex2_s = cp.eq_mp_rev(u2, or2)?;
                    let r_out = {
                        let ctx = {
                            let a = cp.arena_mut();
                            let v = a.mk_fvar(90, w_os);
                            let app = mk_app2(a, rw, v, wa);
                            mk_lam(a, 90, w_os, app)
                        };
                        let rw_r = cp.rewrite_ctx(ctx, eq_wo)?;
                        cp.eq_mp_rev(rw_r, h_r)?
                    };
                    let cj = cp.conj(l, ex2_s, r_out)?;
                    let g = cp.exists_intro(l, w_abs, pred_goal, wa, cj)?;
                    cp.exists_elim(l, h_ex, 60, r, g)?
                };

                // Case 1b: StepReq
                let c_req = {
                    let h_ex_s = cp.assume(ex_req_tm);
                    let h_ex_q = cp.assume(ex_req_q_tm);
                    let h_eq = cp.assume(eq_req_tm);
                    let rw1 = rewrite_sr_case(cp, h_eq, fr1, fq1, ft1, ff1)?;
                    let red1 = use_step_res_case_req(cp, step_res_case_req, s, q, r, b, sv_c, qv_c, fr1, fq1, ft1, ff1)?;
                    let b1 = cp.beta_reduce_n(fq1, &[sv_c, qv_c])?;
                    let t1 = cp.trans_chain(&[rw1, red1, b1])?;
                    let h_body1 = cp.eq_mp(t1, h_d1)?;
                    let h_vreq = cp.conj_l(l, h_body1)?;
                    let h_ex_rep = cp.conj_r(l, h_body1)?;

                    let rep_v = cp.arena_mut().mk_fvar(65, p);
                    let won_v = cp.arena_mut().mk_fvar(66, w_os);
                    let tr_tail_v = cp.arena_mut().mk_fvar(67, tr_ty);
                    let fev_v = cp.arena_mut().mk_fvar(68, fe);

                    let (hstep_os_tm, ok_br1_tm, fc_br1_tm, tt_conj_tm, fe_conj_tm) = {
                        let a = cp.arena_mut();
                        let b8 = ty_bv8(a);
                        let c_hs = a.mk_const(C_HANDLER_STEP, vec![w_os, q, p]);
                        let h_step = a.mk_app(c_hs, h_os);
                        let c_vr = a.mk_const(C_SIG_VALID_REPLY, vec![q, p]);
                        let sig_vrep = a.mk_app(c_vr, sig);
                        let c_tg = a.mk_const(C_SIG_TAG_OF, vec![q, p]);
                        let sig_tag = a.mk_app(c_tg, sig);
                        let hstep_os_tm = mk_app_many(a, h_step, &[wo, qv_c, rep_v, won_v]);
                        let vrep_tm = mk_app2(a, sig_vrep, qv_c, rep_v);
                        let c_eio = a.mk_const(C_EV_IO, vec![q, p, r]);
                        let ev_io = mk_app2(a, c_eio, qv_c, rep_v);
                        let some_r = mk_some(a, p, rep_v);
                        let c_ex1 = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_os]);
                        let ex1_rec = mk_app_many(a, c_ex1, &[sig, h_os, m, f_var, sv_c, some_r, won_v, tr_tail_v, s_out, wo_out]);
                        let io_tr = mk_cons(a, ev_ty, ev_io, tr_tail_v);
                        let eq_io = a.mk_eq_typed(tr_ty, tr, io_tr);
                        let tt_conj_tm = mk_c_and(a, eq_io, ex1_rec);
                        let ok_ex1_tm = mk_c_exists(a, 67, tr_ty, tt_conj_tm);
                        let ok_br1_tm = mk_c_and(a, vrep_tm, ok_ex1_tm);

                        let dom_tag = a.mk_const(C_FAIL_TRACE_DOMAIN_TAG, Vec::new());
                        let c_efc = a.mk_const(C_EV_FAIL_CLOSED, vec![q, p, r]);
                        let ev_fc = mk_app2(a, c_efc, fev_v, dom_tag);
                        let c_ft = a.mk_const(C_FAIL_REQ_TAG, Vec::new());
                        let fev_tag = a.mk_app(c_ft, fev_v);
                        let req_tag = a.mk_app(sig_tag, qv_c);
                        let nil_tr = mk_nil(a, ev_ty);
                        let fc_tr = mk_cons(a, ev_ty, ev_fc, nil_tr);
                        let eq_fc_tr = a.mk_eq_typed(tr_ty, tr, fc_tr);
                        let eq_fc_tg = a.mk_eq_typed(b8, fev_tag, req_tag);
                        let eq_s = a.mk_eq_typed(s, s_out, st);
                        let eq_wo = a.mk_eq_typed(w_os, wo_out, wo);
                        let eq_sw = mk_c_and(a, eq_s, eq_wo);
                        let fc_in = mk_c_and(a, eq_fc_tg, eq_sw);
                        let fe_conj_tm = mk_c_and(a, eq_fc_tr, fc_in);
                        let fc_ex1_tm = mk_c_exists(a, 68, fe, fe_conj_tm);
                        let nv = mk_c_not(a, vrep_tm);
                        let fc_br1_tm = mk_c_and(a, nv, fc_ex1_tm);
                        (hstep_os_tm, ok_br1_tm, fc_br1_tm, tt_conj_tm, fe_conj_tm)
                    };
                    let or_br1 = mk_c_or(cp.arena_mut(), ok_br1_tm, fc_br1_tm);
                    let inner_wn_tm = mk_c_and(cp.arena_mut(), hstep_os_tm, or_br1);
                    let ex_wn_tm = mk_c_exists(cp.arena_mut(), 66, w_os, inner_wn_tm);
                    let h_ex_wn = cp.assume(ex_wn_tm);
                    let h_wn = cp.assume(inner_wn_tm);
                    let h_hstep_os = cp.conj_l(l, h_wn)?;
                    let h_or_br = cp.conj_r(l, h_wn)?;

                    // Use HandlerSimulates step_clause to get ∃ wan. h_step H_abs wa qv_c rep_v wan ∧ R won_v wan!
                    let hs_inst = cp.forall_elim_many(l, hs_step_all, &[qv_c, rep_v, won_v])?;
                    let h_ex_wan = cp.mp(l, hs_inst, h_hstep_os)?;
                    let wan_v = cp.arena_mut().mk_fvar(64, w_abs);
                    let wan_conj_tm = {
                        let a = cp.arena_mut();
                        let c_hs = a.mk_const(C_HANDLER_STEP, vec![w_abs, q, p]);
                        let h_step = a.mk_app(c_hs, h_abs);
                        let ab_s = mk_app_many(a, h_step, &[wa, qv_c, rep_v, wan_v]);
                        let r_n = mk_app2(a, rw, won_v, wan_v);
                        mk_c_and(a, ab_s, r_n)
                    };
                    let h_wan = cp.assume(wan_conj_tm);
                    let h_hstep_ab = cp.conj_l(l, h_wan)?;
                    let h_r_wn = cp.conj_r(l, h_wan)?;

                    let mk_ok2_for = |a: &mut HolArena, wa_o: TermId, rep_t: TermId, wn_t: TermId| -> TermId {
                        let c_vr = a.mk_const(C_SIG_VALID_REPLY, vec![q, p]);
                        let sig_vrep = a.mk_app(c_vr, sig);
                        let vr = mk_app2(a, sig_vrep, qv_c, rep_t);
                        let tt = a.mk_fvar(45, tr_ty);
                        let c_eio = a.mk_const(C_EV_IO, vec![q, p, r]);
                        let ev_io = mk_app2(a, c_eio, qv_c, rep_t);
                        let sr_p = mk_some(a, p, rep_t);
                        let c_ex2 = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_abs]);
                        let ex2_tt = mk_app_many(a, c_ex2, &[sig, h_abs, m, f_var, sv_c, sr_p, wn_t, tt, s_out, wa_o]);
                        let io_tr = mk_cons(a, ev_ty, ev_io, tt);
                        let eq_io = a.mk_eq_typed(tr_ty, tr, io_tr);
                        let cnd = mk_c_and(a, eq_io, ex2_tt);
                        let ex = mk_c_exists(a, 45, tr_ty, cnd);
                        mk_c_and(a, vr, ex)
                    };

                    let mk_fc2_for = |a: &mut HolArena, wa_o: TermId, rep_t: TermId| -> TermId {
                        let b8 = ty_bv8(a);
                        let c_vr = a.mk_const(C_SIG_VALID_REPLY, vec![q, p]);
                        let sig_vrep = a.mk_app(c_vr, sig);
                        let vr = mk_app2(a, sig_vrep, qv_c, rep_t);
                        let nv = mk_c_not(a, vr);
                        let fe_b = a.mk_fvar(46, fe);
                        let dom_tag = a.mk_const(C_FAIL_TRACE_DOMAIN_TAG, Vec::new());
                        let c_efc = a.mk_const(C_EV_FAIL_CLOSED, vec![q, p, r]);
                        let ev_fc = mk_app2(a, c_efc, fe_b, dom_tag);
                        let c_ft = a.mk_const(C_FAIL_REQ_TAG, Vec::new());
                        let fev_tag = a.mk_app(c_ft, fe_b);
                        let c_tg = a.mk_const(C_SIG_TAG_OF, vec![q, p]);
                        let sig_tag = a.mk_app(c_tg, sig);
                        let req_tag = a.mk_app(sig_tag, qv_c);
                        let nil_tr = mk_nil(a, ev_ty);
                        let fc_tr = mk_cons(a, ev_ty, ev_fc, nil_tr);
                        let eq_fc_tr = a.mk_eq_typed(tr_ty, tr, fc_tr);
                        let eq_fc_tg = a.mk_eq_typed(b8, fev_tag, req_tag);
                        let eq_s = a.mk_eq_typed(s, s_out, st);
                        let eq_wa = a.mk_eq_typed(w_abs, wa_o, wa);
                        let eq_sw = mk_c_and(a, eq_s, eq_wa);
                        let fc_in = mk_c_and(a, eq_fc_tg, eq_sw);
                        let fc_all = mk_c_and(a, eq_fc_tr, fc_in);
                        let ex = mk_c_exists(a, 46, fe, fc_all);
                        mk_c_and(a, nv, ex)
                    };

                    // Sub-branch 1b-i: ok_br1
                    let br_ok = {
                        let h_ok = cp.assume(ok_br1_tm);
                        let h_vrep = cp.conj_l(l, h_ok)?;
                        let h_ex_tt = cp.conj_r(l, h_ok)?;
                        let h_tt = cp.assume(tt_conj_tm);
                        let eq_tr = cp.conj_l(l, h_tt)?;
                        let h_rec1 = cp.conj_r(l, h_tt)?;
                        let some_rep = mk_some(cp.arena_mut(), p, rep_v);
                        let ih_inst = cp.forall_elim_many(l, h_ih, &[sv_c, some_rep, won_v, wan_v, tr_tail_v, s_out, wo_out])?;
                        let ih_1 = cp.mp(l, ih_inst, h_r_wn)?;
                        let ih_res = cp.mp(l, ih_1, h_rec1)?;
                        let wa_out = cp.arena_mut().mk_fvar(69, w_abs);
                        let ih_body_tm = {
                            let a = cp.arena_mut();
                            let c2 = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_abs]);
                            let ex2_rec = mk_app_many(a, c2, &[sig, h_abs, m, f_var, sv_c, some_rep, wan_v, tr_tail_v, s_out, wa_out]);
                            let ro = mk_app2(a, rw, wo_out, wa_out);
                            mk_c_and(a, ex2_rec, ro)
                        };
                        let h_ih_b = cp.assume(ih_body_tm);
                        let h_rec2 = cp.conj_l(l, h_ih_b)?;
                        let h_rout = cp.conj_r(l, h_ih_b)?;

                        let (u2, _d2, cr2, fr2, fq2, ft2, ff2) = build_u2_parts(cp, wa_out)?;
                        let rw2 = rewrite_sr_case(cp, h_eq, fr2, fq2, ft2, ff2)?;
                        let red2 = use_step_res_case_req(cp, step_res_case_req, s, q, r, b, sv_c, qv_c, fr2, fq2, ft2, ff2)?;
                        let b2 = cp.beta_reduce_n(fq2, &[sv_c, qv_c])?;
                        let t2 = cp.trans_chain(&[rw2, red2, b2])?;

                        let (pred_tt2, fc_br2_tm, pred_wn2, pred_rep2) = {
                            let a = cp.arena_mut();
                            let c_eio = a.mk_const(C_EV_IO, vec![q, p, r]);
                            let ev_io = mk_app2(a, c_eio, qv_c, rep_v);
                            let tt = a.mk_fvar(45, tr_ty);
                            let c2 = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_abs]);
                            let ex2_tt = mk_app_many(a, c2, &[sig, h_abs, m, f_var, sv_c, some_rep, wan_v, tt, s_out, wa_out]);
                            let io_tr = mk_cons(a, ev_ty, ev_io, tt);
                            let eq_io = a.mk_eq_typed(tr_ty, tr, io_tr);
                            let cnd = mk_c_and(a, eq_io, ex2_tt);
                            let pred_tt2 = mk_lam(a, 45, tr_ty, cnd);

                            let fc_br2_tm = mk_fc2_for(a, wa_out, rep_v);

                            let c_hs = a.mk_const(C_HANDLER_STEP, vec![w_abs, q, p]);
                            let h_step = a.mk_app(c_hs, h_abs);
                            let wn_b = a.mk_fvar(44, w_abs);
                            let hs_wn = mk_app_many(a, h_step, &[wa, qv_c, rep_v, wn_b]);
                            let ok_wn = mk_ok2_for(a, wa_out, rep_v, wn_b);
                            let or_wn = mk_c_or(a, ok_wn, fc_br2_tm);
                            let c_wn = mk_c_and(a, hs_wn, or_wn);
                            let pred_wn2 = mk_lam(a, 44, w_abs, c_wn);

                            let rep_b = a.mk_fvar(43, p);
                            let hs_rb = mk_app_many(a, h_step, &[wa, qv_c, rep_b, wn_b]);
                            let ok_rb = mk_ok2_for(a, wa_out, rep_b, wn_b);
                            let fc_rb = mk_fc2_for(a, wa_out, rep_b);
                            let or_rb = mk_c_or(a, ok_rb, fc_rb);
                            let c_rb = mk_c_and(a, hs_rb, or_rb);
                            let ex_rb = mk_c_exists(a, 44, w_abs, c_rb);
                            let pred_rep2 = mk_lam(a, 43, p, ex_rb);
                            (pred_tt2, fc_br2_tm, pred_wn2, pred_rep2)
                        };
                        let cj_tt = cp.conj(l, eq_tr, h_rec2)?;
                        let ex_tt2 = cp.exists_intro(l, tr_ty, pred_tt2, tr_tail_v, cj_tt)?;
                        let ok2 = cp.conj(l, h_vrep, ex_tt2)?;
                        let or_br2 = cp.or_intro_l(l, ok2, fc_br2_tm)?;
                        let cj_wn = cp.conj(l, h_hstep_ab, or_br2)?;
                        let ex_wn2 = cp.exists_intro(l, w_abs, pred_wn2, wan_v, cj_wn)?;
                        let ex_rep2 = cp.exists_intro(l, p, pred_rep2, rep_v, ex_wn2)?;
                        let body2 = cp.conj(l, h_vreq, ex_rep2)?;
                        let d2_step = cp.eq_mp_rev(t2, body2)?;
                        let or2 = cp.or_intro_l(l, d2_step, cr2)?;
                        let ex2_s = cp.eq_mp_rev(u2, or2)?;
                        let cj_g = cp.conj(l, ex2_s, h_rout)?;
                        let g_ih = cp.exists_intro(l, w_abs, pred_goal, wa_out, cj_g)?;
                        let g_tt = cp.exists_elim(l, ih_res, 69, w_abs, g_ih)?;
                        cp.exists_elim(l, h_ex_tt, 67, tr_ty, g_tt)?
                    };

                    // Sub-branch 1b-ii: fc_br1
                    let br_fc = {
                        let h_fc = cp.assume(fc_br1_tm);
                        let h_nvrep = cp.conj_l(l, h_fc)?;
                        let h_ex_fe = cp.conj_r(l, h_fc)?;
                        let h_fe = cp.assume(fe_conj_tm);
                        let eq_tr = cp.conj_l(l, h_fe)?;
                        let rest_fe = cp.conj_r(l, h_fe)?;
                        let eq_tag = cp.conj_l(l, rest_fe)?;
                        let eq_sw = cp.conj_r(l, rest_fe)?;
                        let eq_s = cp.conj_l(l, eq_sw)?;
                        let eq_wo = cp.conj_r(l, eq_sw)?;

                        let (u2, _d2, cr2, fr2, fq2, ft2, ff2) = build_u2_parts(cp, wa)?;
                        let rw2 = rewrite_sr_case(cp, h_eq, fr2, fq2, ft2, ff2)?;
                        let red2 = use_step_res_case_req(cp, step_res_case_req, s, q, r, b, sv_c, qv_c, fr2, fq2, ft2, ff2)?;
                        let b2 = cp.beta_reduce_n(fq2, &[sv_c, qv_c])?;
                        let t2 = cp.trans_chain(&[rw2, red2, b2])?;

                        let (pred_fe2, ok_br2_tm, pred_wn2, pred_rep2) = {
                            let a = cp.arena_mut();
                            let b8 = ty_bv8(a);
                            let dom_tag = a.mk_const(C_FAIL_TRACE_DOMAIN_TAG, Vec::new());
                            let nil_tr = mk_nil(a, ev_ty);
                            let eq_s2 = a.mk_eq_typed(s, s_out, st);
                            let eq_w2 = a.mk_eq_typed(w_abs, wa, wa);
                            let eq_sw2 = mk_c_and(a, eq_s2, eq_w2);
                            let fe_b = a.mk_fvar(46, fe);
                            let c_efc = a.mk_const(C_EV_FAIL_CLOSED, vec![q, p, r]);
                            let ev_fc_b = mk_app2(a, c_efc, fe_b, dom_tag);
                            let c_ft = a.mk_const(C_FAIL_REQ_TAG, Vec::new());
                            let fev_tag_b = a.mk_app(c_ft, fe_b);
                            let c_tg = a.mk_const(C_SIG_TAG_OF, vec![q, p]);
                            let sig_tag = a.mk_app(c_tg, sig);
                            let req_tag = a.mk_app(sig_tag, qv_c);
                            let fc_tr = mk_cons(a, ev_ty, ev_fc_b, nil_tr);
                            let eq_fc_tr = a.mk_eq_typed(tr_ty, tr, fc_tr);
                            let eq_fc_tg = a.mk_eq_typed(b8, fev_tag_b, req_tag);
                            let fc_in = mk_c_and(a, eq_fc_tg, eq_sw2);
                            let fc_all = mk_c_and(a, eq_fc_tr, fc_in);
                            let pred_fe2 = mk_lam(a, 46, fe, fc_all);

                            let ok_br2_tm = mk_ok2_for(a, wa, rep_v, wan_v);
                            let fc_br2_v = mk_fc2_for(a, wa, rep_v);

                            let c_hs = a.mk_const(C_HANDLER_STEP, vec![w_abs, q, p]);
                            let h_step = a.mk_app(c_hs, h_abs);
                            let wn_b = a.mk_fvar(44, w_abs);
                            let hs_wn = mk_app_many(a, h_step, &[wa, qv_c, rep_v, wn_b]);
                            let ok_wn = mk_ok2_for(a, wa, rep_v, wn_b);
                            let or_wn = mk_c_or(a, ok_wn, fc_br2_v);
                            let c_wn = mk_c_and(a, hs_wn, or_wn);
                            let pred_wn2 = mk_lam(a, 44, w_abs, c_wn);

                            let rep_b = a.mk_fvar(43, p);
                            let hs_rb = mk_app_many(a, h_step, &[wa, qv_c, rep_b, wn_b]);
                            let ok_rb = mk_ok2_for(a, wa, rep_b, wn_b);
                            let fc_rb = mk_fc2_for(a, wa, rep_b);
                            let or_rb = mk_c_or(a, ok_rb, fc_rb);
                            let c_rb = mk_c_and(a, hs_rb, or_rb);
                            let ex_rb = mk_c_exists(a, 44, w_abs, c_rb);
                            let pred_rep2 = mk_lam(a, 43, p, ex_rb);
                            (pred_fe2, ok_br2_tm, pred_wn2, pred_rep2)
                        };
                        let r_wa = cp.refl(wa)?;
                        let sw2 = cp.conj(l, eq_s, r_wa)?;
                        let tg_sw = cp.conj(l, eq_tag, sw2)?;
                        let fe2_inner = cp.conj(l, eq_tr, tg_sw)?;
                        let ex_fe2 = cp.exists_intro(l, fe, pred_fe2, fev_v, fe2_inner)?;
                        let fc2 = cp.conj(l, h_nvrep, ex_fe2)?;
                        let or_br2 = cp.or_intro_r(l, ok_br2_tm, fc2)?;
                        let cj_wn = cp.conj(l, h_hstep_ab, or_br2)?;
                        let ex_wn2 = cp.exists_intro(l, w_abs, pred_wn2, wan_v, cj_wn)?;
                        let ex_rep2 = cp.exists_intro(l, p, pred_rep2, rep_v, ex_wn2)?;
                        let body2 = cp.conj(l, h_vreq, ex_rep2)?;
                        let d2_step = cp.eq_mp_rev(t2, body2)?;
                        let or2 = cp.or_intro_l(l, d2_step, cr2)?;
                        let ex2_s = cp.eq_mp_rev(u2, or2)?;
                        let r_out = {
                            let ctx = {
                                let a = cp.arena_mut();
                                let v = a.mk_fvar(90, w_os);
                                let app = mk_app2(a, rw, v, wa);
                                mk_lam(a, 90, w_os, app)
                            };
                            let rw_r = cp.rewrite_ctx(ctx, eq_wo)?;
                            cp.eq_mp_rev(rw_r, h_r)?
                        };
                        let cj_g = cp.conj(l, ex2_s, r_out)?;
                        let g_fe = cp.exists_intro(l, w_abs, pred_goal, wa, cj_g)?;
                        cp.exists_elim(l, h_ex_fe, 68, fe, g_fe)?
                    };

                    let g_or = or_elim_disch(cp, l, h_or_br, ok_br1_tm, br_ok, fc_br1_tm, br_fc)?;
                    let g_wan = cp.exists_elim(l, h_ex_wan, 64, w_abs, g_or)?;
                    let g_wn = cp.exists_elim(l, h_ex_wn, 66, w_os, g_wan)?;
                    let g_rep = cp.exists_elim(l, h_ex_rep, 65, p, g_wn)?;
                    let g_q = cp.exists_elim(l, h_ex_q, 62, q, g_rep)?;
                    cp.exists_elim(l, h_ex_s, 61, s, g_q)?
                };

                // Case 1c: StepTau
                let c_tau = {
                    let h_ex = cp.assume(ex_tau_tm);
                    let h_eq = cp.assume(eq_tau_tm);
                    let rw1 = rewrite_sr_case(cp, h_eq, fr1, fq1, ft1, ff1)?;
                    let red1 = use_step_res_case_tau(cp, step_res_case_tau, s, q, r, b, sv_c, fr1, fq1, ft1, ff1)?;
                    let b1 = cp.beta(ft1, sv_c)?;
                    let t1 = cp.trans_chain(&[rw1, red1, b1])?;
                    let h_rec1 = cp.eq_mp(t1, h_d1)?;

                    let none_p = mk_none(cp.arena_mut(), p);
                    let ih_inst = cp.forall_elim_many(l, h_ih, &[sv_c, none_p, wo, wa, tr, s_out, wo_out])?;
                    let ih_1 = cp.mp(l, ih_inst, h_r)?;
                    let ih_res = cp.mp(l, ih_1, h_rec1)?;
                    let wa_out = cp.arena_mut().mk_fvar(69, w_abs);
                    let ih_body_tm = {
                        let a = cp.arena_mut();
                        let c2 = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_abs]);
                        let ex2_rec = mk_app_many(a, c2, &[sig, h_abs, m, f_var, sv_c, none_p, wa, tr, s_out, wa_out]);
                        let ro = mk_app2(a, rw, wo_out, wa_out);
                        mk_c_and(a, ex2_rec, ro)
                    };
                    let h_ih_b = cp.assume(ih_body_tm);
                    let h_rec2 = cp.conj_l(l, h_ih_b)?;
                    let h_rout = cp.conj_r(l, h_ih_b)?;

                    let (u2, _d2, cr2, fr2, fq2, ft2, ff2) = build_u2_parts(cp, wa_out)?;
                    let rw2 = rewrite_sr_case(cp, h_eq, fr2, fq2, ft2, ff2)?;
                    let red2 = use_step_res_case_tau(cp, step_res_case_tau, s, q, r, b, sv_c, fr2, fq2, ft2, ff2)?;
                    let b2 = cp.beta(ft2, sv_c)?;
                    let t2 = cp.trans_chain(&[rw2, red2, b2])?;
                    let d2_step = cp.eq_mp_rev(t2, h_rec2)?;
                    let or2 = cp.or_intro_l(l, d2_step, cr2)?;
                    let ex2_s = cp.eq_mp_rev(u2, or2)?;
                    let cj = cp.conj(l, ex2_s, h_rout)?;
                    let g_ih = cp.exists_intro(l, w_abs, pred_goal, wa_out, cj)?;
                    let g_wa = cp.exists_elim(l, ih_res, 69, w_abs, g_ih)?;
                    cp.exists_elim(l, h_ex, 61, s, g_wa)?
                };

                // Case 1d: StepFault
                let c_flt = {
                    let h_ex = cp.assume(ex_flt_tm);
                    let h_eq = cp.assume(eq_flt_tm);
                    let rw1 = rewrite_sr_case(cp, h_eq, fr1, fq1, ft1, ff1)?;
                    let red1 = use_step_res_case_fault(cp, step_res_case_fault, s, q, r, b, ev_c, fr1, fq1, ft1, ff1)?;
                    let b1 = cp.beta(ff1, ev_c)?;
                    let t1 = cp.trans_chain(&[rw1, red1, b1])?;
                    let h_body1 = cp.eq_mp(t1, h_d1)?;
                    let eq_tr = cp.conj_l(l, h_body1)?;
                    let eq_sw = cp.conj_r(l, h_body1)?;
                    let eq_s = cp.conj_l(l, eq_sw)?;
                    let eq_wo = cp.conj_r(l, eq_sw)?;

                    let (u2, _d2, cr2, fr2, fq2, ft2, ff2) = build_u2_parts(cp, wa)?;
                    let rw2 = rewrite_sr_case(cp, h_eq, fr2, fq2, ft2, ff2)?;
                    let red2 = use_step_res_case_fault(cp, step_res_case_fault, s, q, r, b, ev_c, fr2, fq2, ft2, ff2)?;
                    let b2 = cp.beta(ff2, ev_c)?;
                    let t2 = cp.trans_chain(&[rw2, red2, b2])?;
                    let r_wa = cp.refl(wa)?;
                    let sw2 = cp.conj(l, eq_s, r_wa)?;
                    let body2 = cp.conj(l, eq_tr, sw2)?;
                    let d2_step = cp.eq_mp_rev(t2, body2)?;
                    let or2 = cp.or_intro_l(l, d2_step, cr2)?;
                    let ex2_s = cp.eq_mp_rev(u2, or2)?;
                    let r_out = {
                        let ctx = {
                            let a = cp.arena_mut();
                            let v = a.mk_fvar(90, w_os);
                            let app = mk_app2(a, rw, v, wa);
                            mk_lam(a, 90, w_os, app)
                        };
                        let rw_r = cp.rewrite_ctx(ctx, eq_wo)?;
                        cp.eq_mp_rev(rw_r, h_r)?
                    };
                    let cj = cp.conj(l, ex2_s, r_out)?;
                    let g = cp.exists_intro(l, w_abs, pred_goal, wa, cj)?;
                    cp.exists_elim(l, h_ex, 63, fe, g)?
                };

                let a_dtf = cp.assume(d_tf_tm);
                let d_tf = or_elim_disch(cp, l, a_dtf, ex_tau_tm, c_tau, ex_flt_tm, c_flt)?;
                let a_drtf = cp.assume(d_rtf_tm);
                let d_rtf = or_elim_disch(cp, l, a_drtf, ex_req_tm, c_req, d_tf_tm, d_tf)?;
                or_elim_disch(cp, l, sr_cases, ex_ret_tm, c_ret, d_rtf_tm, d_rtf)?
            };

            // Branch 2: cl_cr1 (spontaneous crash)
            let br_crash = {
                let h_cr = cp.assume(cl_cr1);
                let h_p_none = cp.conj_l(l, h_cr)?;
                let h_ex_woc = cp.conj_r(l, h_cr)?;
                let woc_v = cp.arena_mut().mk_fvar(70, w_os);
                let trc_v = cp.arena_mut().mk_fvar(71, tr_ty);
                let (rec_st, none_p, trc_conj_tm, ex_trc_tm) = {
                    let a = cp.arena_mut();
                    let cr = a.mk_const(C_ITREE_RECOVER, vec![s, q, p, r]);
                    let mr = a.mk_app(cr, m);
                    let rec_st = a.mk_app(mr, st);
                    let none_p = mk_none(a, p);
                    let c_hc = a.mk_const(C_HANDLER_CRASH, vec![w_os, q, p]);
                    let h_crash = a.mk_app(c_hc, h_os);
                    let ev_cr = a.mk_const(C_EV_CRASH, vec![q, p, r]);
                    let c_ex1 = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_os]);
                    let ex1_c = mk_app_many(a, c_ex1, &[sig, h_os, m, f_var, rec_st, none_p, woc_v, trc_v, s_out, wo_out]);
                    let hc_app = mk_app2(a, h_crash, wo, woc_v);
                    let cr_tr = mk_cons(a, ev_ty, ev_cr, trc_v);
                    let eq_cr = a.mk_eq_typed(tr_ty, tr, cr_tr);
                    let in_c = mk_c_and(a, eq_cr, ex1_c);
                    let trc_conj_tm = mk_c_and(a, hc_app, in_c);
                    let ex_trc_tm = mk_c_exists(a, 71, tr_ty, trc_conj_tm);
                    (rec_st, none_p, trc_conj_tm, ex_trc_tm)
                };
                let h_ex_trc = cp.assume(ex_trc_tm);
                let h_trc = cp.assume(trc_conj_tm);
                let h_hcrash_os = cp.conj_l(l, h_trc)?;
                let h_tr_and_rec = cp.conj_r(l, h_trc)?;
                let eq_tr = cp.conj_l(l, h_tr_and_rec)?;
                let h_rec1 = cp.conj_r(l, h_tr_and_rec)?;

                let hs_cr_el = cp.forall_elim(l, hs_crash_all, woc_v)?;
                let h_ex_wac = cp.mp(l, hs_cr_el, h_hcrash_os)?;
                let wac_v = cp.arena_mut().mk_fvar(73, w_abs);
                let wac_conj_tm = {
                    let a = cp.arena_mut();
                    let c_hc = a.mk_const(C_HANDLER_CRASH, vec![w_abs, q, p]);
                    let h_crash = a.mk_app(c_hc, h_abs);
                    let ab_c = mk_app2(a, h_crash, wa, wac_v);
                    let rn = mk_app2(a, rw, woc_v, wac_v);
                    mk_c_and(a, ab_c, rn)
                };
                let h_wac = cp.assume(wac_conj_tm);
                let h_hcrash_ab = cp.conj_l(l, h_wac)?;
                let h_r_wc = cp.conj_r(l, h_wac)?;

                let ih_inst = cp.forall_elim_many(l, h_ih, &[rec_st, none_p, woc_v, wac_v, trc_v, s_out, wo_out])?;
                let ih_1 = cp.mp(l, ih_inst, h_r_wc)?;
                let ih_res = cp.mp(l, ih_1, h_rec1)?;
                let wa_out = cp.arena_mut().mk_fvar(72, w_abs);
                let ih_body_tm = {
                    let a = cp.arena_mut();
                    let c2 = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_abs]);
                    let ex2_c = mk_app_many(a, c2, &[sig, h_abs, m, f_var, rec_st, none_p, wac_v, trc_v, s_out, wa_out]);
                    let ro = mk_app2(a, rw, wo_out, wa_out);
                    mk_c_and(a, ex2_c, ro)
                };
                let h_ih_b = cp.assume(ih_body_tm);
                let h_rec2 = cp.conj_l(l, h_ih_b)?;
                let h_rout = cp.conj_r(l, h_ih_b)?;

                let (u2, d2_tm, _cr2, _, _, _, _) = build_u2_parts(cp, wa_out)?;
                let (pred_trc2, pred_wc2) = {
                    let a = cp.arena_mut();
                    let c_hc = a.mk_const(C_HANDLER_CRASH, vec![w_abs, q, p]);
                    let h_crash = a.mk_app(c_hc, h_abs);
                    let ev_cr = a.mk_const(C_EV_CRASH, vec![q, p, r]);
                    let tb = a.mk_fvar(49, tr_ty);
                    let c2 = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_abs]);
                    let ex2_tb = mk_app_many(a, c2, &[sig, h_abs, m, f_var, rec_st, none_p, wac_v, tb, s_out, wa_out]);
                    let hc_v = mk_app2(a, h_crash, wa, wac_v);
                    let cr_tb = mk_cons(a, ev_ty, ev_cr, tb);
                    let eq_tb = a.mk_eq_typed(tr_ty, tr, cr_tb);
                    let in_tb = mk_c_and(a, eq_tb, ex2_tb);
                    let c_tb = mk_c_and(a, hc_v, in_tb);
                    let pred_trc2 = mk_lam(a, 49, tr_ty, c_tb);

                    let wb = a.mk_fvar(48, w_abs);
                    let ex2_wb = mk_app_many(a, c2, &[sig, h_abs, m, f_var, rec_st, none_p, wb, tb, s_out, wa_out]);
                    let hc_wb = mk_app2(a, h_crash, wa, wb);
                    let in_wb = mk_c_and(a, eq_tb, ex2_wb);
                    let c_wb = mk_c_and(a, hc_wb, in_wb);
                    let ex_wb = mk_c_exists(a, 49, tr_ty, c_wb);
                    let pred_wc2 = mk_lam(a, 48, w_abs, ex_wb);
                    (pred_trc2, pred_wc2)
                };
                let tr_rec2 = cp.conj(l, eq_tr, h_rec2)?;
                let hc_tr2 = cp.conj(l, h_hcrash_ab, tr_rec2)?;
                let ex_trc2 = cp.exists_intro(l, tr_ty, pred_trc2, trc_v, hc_tr2)?;
                let ex_wc2 = cp.exists_intro(l, w_abs, pred_wc2, wac_v, ex_trc2)?;
                let cr2_s = cp.conj(l, h_p_none, ex_wc2)?;
                let or2 = cp.or_intro_r(l, d2_tm, cr2_s)?;
                let ex2_s = cp.eq_mp_rev(u2, or2)?;
                let cj_g = cp.conj(l, ex2_s, h_rout)?;
                let g_ih = cp.exists_intro(l, w_abs, pred_goal, wa_out, cj_g)?;
                let g_wa = cp.exists_elim(l, ih_res, 72, w_abs, g_ih)?;
                let g_wac = cp.exists_elim(l, h_ex_wac, 73, w_abs, g_wa)?;
                let g_trc = cp.exists_elim(l, h_ex_trc, 71, tr_ty, g_wac)?;
                cp.exists_elim(l, h_ex_woc, 70, w_os, g_trc)?
            };

            let goal_suc = or_elim_disch(cp, l, dis1, step_d1, br_step, cl_cr1, br_crash)?;
            let d = cp.disch_many(l, &[r_w, ex_os_s], goal_suc)?;
            let fa = cp.forall_intro_many(
                l,
                &[(10, s), (11, opt_p), (12, w_os), (13, w_abs), (14, tr_ty), (15, s), (16, w_os)],
                d,
            )?;
            let b_sf = cp.beta(pred_f, sf)?;
            let p_sf = cp.eq_mp_rev(b_sf, fa)?;
            let imp = cp.disch(l, pf_tm, p_sf)?;
            cp.forall_intro(l, 5, nat, imp)?
        };

        let ind_all = cp.nat_ind(&pc.na.nl, pred_f, base_step, ind_step)?;
        let res_f = cp.forall_elim(l, ind_all, f_var)?;
        let fa_f = cp.forall_intro(l, 5, nat, res_f)?;
        cp.disch(l, hsim_tm, fa_f)
    })?;

    // 2. itree_handler_refines_compose (Cross-OS portability theorem!):
    //    HandlerSimulates R H_os H_abs ==> R w_os w_abs ==> ITreeSafe sig H_abs M w_abs P ==> ITreeSafe sig H_os M w_os P
    let itree_handler_refines_compose = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s, q, p, r, w_os, w_abs, sig, rw, h_os, h_abs, m, wo, wa, pred, nat, opt_p, tr_ty, tr, hsim_tm, r_init_tm, safe_ab_tm, t_os_tm) = {
            let a = cp.arena_mut();
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let w_os = a.ty_var(4);
            let w_abs = a.ty_var(5);
            let b = a.ty_bool();
            let nat = ty_nat(a);
            let opt_p = ty_option(a, p);
            let tr_ty = ty_trace(a, q, p, r);
            let sig_ty = ty_eff_sig(a, q, p);
            let rw_ty = ty_fun_many(a, &[w_os, w_abs], b);
            let ho_ty = ty_handler(a, w_os, q, p);
            let ha_ty = ty_handler(a, w_abs, q, p);
            let m_ty = ty_itree(a, s, q, p, r);
            let pred_ty = a.ty_fun(tr_ty, b);
            let sig = a.mk_fvar(0, sig_ty);
            let rw = a.mk_fvar(1, rw_ty);
            let h_os = a.mk_fvar(2, ho_ty);
            let h_abs = a.mk_fvar(3, ha_ty);
            let m = a.mk_fvar(4, m_ty);
            let wo = a.mk_fvar(5, w_os);
            let wa = a.mk_fvar(6, w_abs);
            let pred = a.mk_fvar(7, pred_ty);
            let tr = a.mk_fvar(10, tr_ty);
            let c_hs = a.mk_const(C_HANDLER_SIMULATES, vec![w_os, w_abs, q, p]);
            let hsim_tm = mk_app3(a, c_hs, rw, h_os, h_abs);
            let r_init_tm = mk_app2(a, rw, wo, wa);
            let c_sab = a.mk_const(C_ITREE_SAFE, vec![s, q, p, r, w_abs]);
            let safe_ab_tm = mk_app_many(a, c_sab, &[sig, h_abs, m, wa, pred]);
            let c_tos = a.mk_const(C_ITREE_TRACE_OF, vec![s, q, p, r, w_os]);
            let t_os_tm = mk_app_many(a, c_tos, &[sig, h_os, m, wo, tr]);
            (s, q, p, r, w_os, w_abs, sig, rw, h_os, h_abs, m, wo, wa, pred, nat, opt_p, tr_ty, tr, hsim_tm, r_init_tm, safe_ab_tm, t_os_tm)
        };
        let h_hsim = cp.assume(hsim_tm);
        let h_rinit = cp.assume(r_init_tm);
        let h_safe_ab_raw = cp.assume(safe_ab_tm);
        let u_sab = use_itree_safe_unfold(cp, itree_safe_unfold, s, q, p, r, w_abs, sig, h_abs, m, wa, pred)?;
        let h_sab = cp.eq_mp(u_sab, h_safe_ab_raw)?;
        let imp_p = cp.forall_elim(l, h_sab, tr)?;

        let sim_exec_step = {
            let concl = {
                let a = cp.arena_mut();
                let st = a.mk_fvar(10, s);
                let prep = a.mk_fvar(11, opt_p);
                let wo_v = a.mk_fvar(12, w_os);
                let wa_v = a.mk_fvar(13, w_abs);
                let tr_v = a.mk_fvar(14, tr_ty);
                let s_o = a.mk_fvar(15, s);
                let wo_o = a.mk_fvar(16, w_os);
                let wa_o = a.mk_fvar(17, w_abs);
                let fv = a.mk_fvar(5, nat);
                let c_os = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_os]);
                let ex_os = mk_app_many(a, c_os, &[sig, h_os, m, fv, st, prep, wo_v, tr_v, s_o, wo_o]);
                let c_ab = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_abs]);
                let ex_ab = mk_app_many(a, c_ab, &[sig, h_abs, m, fv, st, prep, wa_v, tr_v, s_o, wa_o]);
                let rw_v = mk_app2(a, rw, wo_v, wa_v);
                let ro = mk_app2(a, rw, wo_o, wa_o);
                let cj = mk_c_and(a, ex_ab, ro);
                let ex = mk_c_exists(a, 17, w_abs, cj);
                let i2 = mk_c_imp(a, ex_os, ex);
                let mut inner = mk_c_imp(a, rw_v, i2);
                for &(vid, vty) in [
                    (16, w_os),
                    (15, s),
                    (14, tr_ty),
                    (13, w_abs),
                    (12, w_os),
                    (11, opt_p),
                    (10, s),
                    (5, nat),
                ]
                .iter()
                {
                    inner = mk_c_forall(a, vid, vty, inner);
                }
                mk_c_imp(a, hsim_tm, inner)
            };
            let lem = cp.use_lemma(itree_handler_sim_exec, concl, vec![], vec![])?;
            cp.mp(l, lem, h_hsim)?
        };

        let u_tos = use_itree_trace_of_unfold(cp, itree_trace_of_unfold, s, q, p, r, w_os, sig, h_os, m, wo, tr)?;
        let u_tab = use_itree_trace_of_unfold(cp, itree_trace_of_unfold, s, q, p, r, w_abs, sig, h_abs, m, wa, tr)?;
        let a_tos = cp.assume(t_os_tm);
        let h_ex_f = cp.eq_mp(u_tos, a_tos)?;
        let fv = cp.arena_mut().mk_fvar(20, nat);
        let so = cp.arena_mut().mk_fvar(21, s);
        let woo = cp.arena_mut().mk_fvar(22, w_os);
        let (init_s, none_p, ex_os_tm, ex_w_tm, ex_s_tm) = {
            let a = cp.arena_mut();
            let ci = a.mk_const(C_ITREE_INIT, vec![s, q, p, r]);
            let init_s = a.mk_app(ci, m);
            let none_p = mk_none(a, p);
            let c_os = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_os]);
            let ex_os_tm = mk_app_many(a, c_os, &[sig, h_os, m, fv, init_s, none_p, wo, tr, so, woo]);
            let ex_w_tm = mk_c_exists(a, 22, w_os, ex_os_tm);
            let ex_s_tm = mk_c_exists(a, 21, s, ex_w_tm);
            (init_s, none_p, ex_os_tm, ex_w_tm, ex_s_tm)
        };
        let h_ex_s = cp.assume(ex_s_tm);
        let h_ex_w = cp.assume(ex_w_tm);
        let h_ex_os = cp.assume(ex_os_tm);
        let inst = cp.forall_elim_many(l, sim_exec_step, &[fv, init_s, none_p, wo, wa, tr, so, woo])?;
        let i1 = cp.mp(l, inst, h_rinit)?;
        let res = cp.mp(l, i1, h_ex_os)?;
        let wao = cp.arena_mut().mk_fvar(23, w_abs);
        let res_b_tm = {
            let a = cp.arena_mut();
            let c_ab = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_abs]);
            let ex_ab = mk_app_many(a, c_ab, &[sig, h_abs, m, fv, init_s, none_p, wa, tr, so, wao]);
            let ro = mk_app2(a, rw, woo, wao);
            mk_c_and(a, ex_ab, ro)
        };
        let a_res = cp.assume(res_b_tm);
        let h_ex_ab = cp.conj_l(l, a_res)?;
        let (pw2, ps2, pf2) = {
            let a = cp.arena_mut();
            let wb = a.mk_fvar(12, w_abs);
            let sb = a.mk_fvar(11, s);
            let fb = a.mk_fvar(10, nat);
            let c_ab = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w_abs]);
            let ew = mk_app_many(a, c_ab, &[sig, h_abs, m, fv, init_s, none_p, wa, tr, so, wb]);
            let pw2 = mk_lam(a, 12, w_abs, ew);
            let es = mk_app_many(a, c_ab, &[sig, h_abs, m, fv, init_s, none_p, wa, tr, sb, wb]);
            let ex_es = mk_c_exists(a, 12, w_abs, es);
            let ps2 = mk_lam(a, 11, s, ex_es);
            let ef = mk_app_many(a, c_ab, &[sig, h_abs, m, fb, init_s, none_p, wa, tr, sb, wb]);
            let ex_ef1 = mk_c_exists(a, 12, w_abs, ef);
            let ex_ef2 = mk_c_exists(a, 11, s, ex_ef1);
            let pf2 = mk_lam(a, 10, nat, ex_ef2);
            (pw2, ps2, pf2)
        };
        let g_w = cp.exists_intro(l, w_abs, pw2, wao, h_ex_ab)?;
        let g_s = cp.exists_intro(l, s, ps2, so, g_w)?;
        let g_f = cp.exists_intro(l, nat, pf2, fv, g_s)?;
        let g_tab = cp.eq_mp_rev(u_tab, g_f)?;
        let g_p = cp.mp(l, imp_p, g_tab)?;
        let g1 = cp.exists_elim(l, res, 23, w_abs, g_p)?;
        let g2 = cp.exists_elim(l, h_ex_w, 22, w_os, g1)?;
        let g3 = cp.exists_elim(l, h_ex_s, 21, s, g2)?;
        let g4 = cp.exists_elim(l, h_ex_f, 20, nat, g3)?;
        let imp_os = cp.disch(l, t_os_tm, g4)?;
        let fa_os = cp.forall_intro(l, 10, tr_ty, imp_os)?;
        let u_sos = use_itree_safe_unfold(cp, itree_safe_unfold, s, q, p, r, w_os, sig, h_os, m, wo, pred)?;
        let g_sos = cp.eq_mp_rev(u_sos, fa_os)?;
        cp.disch_many(l, &[hsim_tm, r_init_tm, safe_ab_tm], g_sos)
    })?;

    Ok((itree_handler_sim_exec, itree_handler_refines_compose))
}

#[allow(clippy::too_many_arguments)]
fn admit_closed_effects_theorems(
    core: &mut Core,
    pc: &ProofCombinatorHashes,
    eff_req_rec: &RecordDefTypeHashes,
    req_fs_write_def: Hash,
    req_proc_spawn_def: Hash,
    closed_effects_unfold: Hash,
    mine_allow_pred_unfold: Hash,
    itree_bind_unfold: Hash,
    itree_step_mk: Hash,
    step_res_case_ret: Hash,
    step_res_case_req: Hash,
    step_res_case_tau: Hash,
    step_res_case_fault: Hash,
    step_res_cases: Hash,
    step_res_map_state_ret: Hash,
    step_res_map_state_req: Hash,
    step_res_map_state_tau: Hash,
    step_res_map_state_fault: Hash,
) -> Result<(Hash, Hash, Hash), CombError> {
    let l: &LogicHashes = &pc.na.nl.logic;

    // 1. closed_effects_compose:
    //    ClosedEffects allow m ==> (∀ a. ClosedEffects allow (k a)) ==> ClosedEffects allow (itree_bind m k)
    let closed_effects_compose = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s1, s2, q, p, ta, tb, b, opt_p, fe, a_s2, st, allow, m, k, closed_m_tm, closed_k_tm) = {
            let a = cp.arena_mut();
            let s1 = a.ty_var(0);
            let s2 = a.ty_var(1);
            let q = a.ty_var(2);
            let p = a.ty_var(3);
            let ta = a.ty_var(4);
            let tb = a.ty_var(5);
            let b = a.ty_bool();
            let opt_p = ty_option(a, p);
            let fe = ty_fail_event(a);
            let a_s2 = ty_pair(a, ta, s2);
            let st = ty_sum(a, s1, a_s2);
            let allow_ty = a.ty_fun(q, b);
            let m_ty = ty_itree(a, s1, q, p, ta);
            let m2_ty = ty_itree(a, s2, q, p, tb);
            let k_ty = a.ty_fun(ta, m2_ty);
            let allow = a.mk_fvar(0, allow_ty);
            let m = a.mk_fvar(1, m_ty);
            let k = a.mk_fvar(2, k_ty);
            let cm = a.mk_const(C_CLOSED_EFFECTS, vec![s1, q, p, ta]);
            let closed_m_tm = mk_app2(a, cm, allow, m);
            let av = a.mk_fvar(10, ta);
            let ka = a.mk_app(k, av);
            let ck = a.mk_const(C_CLOSED_EFFECTS, vec![s2, q, p, tb]);
            let ck_app = mk_app2(a, ck, allow, ka);
            let closed_k_tm = mk_c_forall(a, 10, ta, ck_app);
            (s1, s2, q, p, ta, tb, b, opt_p, fe, a_s2, st, allow, m, k, closed_m_tm, closed_k_tm)
        };

        let unfold_closed = |cp: &mut CombProof<'_>, ss: TypeId, rr: TypeId, mm: TermId| -> Result<Step, CombError> {
            let concl = {
                let a = cp.arena_mut();
                let v0 = a.ty_var(0);
                let v1 = a.ty_var(1);
                let v2 = a.ty_var(2);
                let v3 = a.ty_var(3);
                let al_ty = a.ty_fun(v1, b);
                let mm_ty = ty_itree(a, v0, v1, v2, v3);
                let o_p = ty_option(a, v2);
                let sr_ty = ty_step_res(a, v0, v1, v3);
                let x0 = a.mk_fvar(0, al_ty);
                let x1 = a.mk_fvar(1, mm_ty);
                let cc = a.mk_const(C_CLOSED_EFFECTS, vec![v0, v1, v2, v3]);
                let lhs = mk_app2(a, cc, x0, x1);
                let z0 = a.mk_fvar(10, v0);
                let z1 = a.mk_fvar(11, o_p);
                let z2 = a.mk_fvar(12, v0);
                let z3 = a.mk_fvar(13, v1);
                let c_st = a.mk_const(C_ITREE_STEP, vec![v0, v1, v2, v3]);
                let mst = a.mk_app(c_st, x1);
                let sr = mk_app2(a, mst, z0, z1);
                let c_rq = a.mk_const(C_STEP_REQ, vec![v0, v1, v3]);
                let rq = mk_app2(a, c_rq, z2, z3);
                let eq = a.mk_eq_typed(sr_ty, sr, rq);
                let al = a.mk_app(x0, z3);
                let imp = mk_c_imp(a, eq, al);
                let f1 = mk_c_forall(a, 13, v1, imp);
                let f2 = mk_c_forall(a, 12, v0, f1);
                let f3 = mk_c_forall(a, 11, o_p, f2);
                let rhs = mk_c_forall(a, 10, v0, f3);
                a.mk_eq_typed(b, lhs, rhs)
            };
            let al_ty = cp.arena_mut().ty_fun(q, b);
            let mm_ty = ty_itree(cp.arena_mut(), ss, q, p, rr);
            cp.use_lemma(
                closed_effects_unfold,
                concl,
                vec![(0, ss), (1, q), (2, p), (3, rr)],
                vec![(0, al_ty, allow), (1, mm_ty, mm)],
            )
        };

        let bind_mk = {
            let a = cp.arena_mut();
            let cb = a.mk_const(C_ITREE_BIND, vec![s1, s2, q, p, ta, tb]);
            mk_app2(a, cb, m, k)
        };
        let u_cm = unfold_closed(cp, s1, ta, m)?;
        let a_cm = cp.assume(closed_m_tm);
        let h_cm = cp.eq_mp(u_cm, a_cm)?;
        let h_ck_all = cp.assume(closed_k_tm);

        let sv = cp.arena_mut().mk_fvar(20, st);
        let prep = cp.arena_mut().mk_fvar(21, opt_p);
        let sn = cp.arena_mut().mk_fvar(22, st);
        let req = cp.arena_mut().mk_fvar(23, q);
        let sres_b = ty_step_res(cp.arena_mut(), st, q, tb);

        let step_bind_tm = {
            let a = cp.arena_mut();
            let c_st = a.mk_const(C_ITREE_STEP, vec![st, q, p, tb]);
            let ms = a.mk_app(c_st, bind_mk);
            mk_app2(a, ms, sv, prep)
        };
        let target_req_tm = {
            let a = cp.arena_mut();
            let c_rq = a.mk_const(C_STEP_REQ, vec![st, q, tb]);
            mk_app2(a, c_rq, sn, req)
        };
        let eq_hyp_tm = cp.arena_mut().mk_eq_typed(sres_b, step_bind_tm, target_req_tm);
        let h_eq_bind = cp.assume(eq_hyp_tm);
        let goal_tm = cp.arena_mut().mk_app(allow, req);

        // Helper: from `StepReq x q' = StepReq sn req`, derive `q' = req` via StepResCase!
        let extract_req_eq = |cp: &mut CombProof<'_>, x_tm: TermId, q_tm: TermId, eq_step: Step| -> Result<Step, CombError> {
            let (fr_d, fq_d, ft_d, ff_d) = {
                let a = cp.arena_mut();
                let fr_d = mk_lam(a, 80, tb, q_tm);
                let q82 = a.mk_fvar(82, q);
                let fq_d = mk_lam_many(a, &[(81, st), (82, q)], q82);
                let ft_d = mk_lam(a, 83, st, q_tm);
                let ff_d = mk_lam(a, 84, fe, q_tm);
                (fr_d, fq_d, ft_d, ff_d)
            };
            let ctx = {
                let a = cp.arena_mut();
                let v = a.mk_fvar(85, sres_b);
                let cc = a.mk_const(C_STEP_RES_CASE, vec![st, q, tb, q]);
                let app = mk_app_many(a, cc, &[v, fr_d, fq_d, ft_d, ff_d]);
                mk_lam(a, 85, sres_b, app)
            };
            let rw = cp.rewrite_ctx(ctx, eq_step)?;
            let r_l = use_step_res_case_req(cp, step_res_case_req, st, q, tb, q, x_tm, q_tm, fr_d, fq_d, ft_d, ff_d)?;
            let b_l = cp.beta_reduce_n(fq_d, &[x_tm, q_tm])?;
            let r_r = use_step_res_case_req(cp, step_res_case_req, st, q, tb, q, sn, req, fr_d, fq_d, ft_d, ff_d)?;
            let b_r = cp.beta_reduce_n(fq_d, &[sn, req])?;
            let l_chain = cp.trans(r_l, b_l)?;
            let l_sym = cp.sym(l_chain)?;
            cp.trans_chain(&[l_sym, rw, r_r, b_r])
        };

        // Helper: from `StepRet/StepTau/StepFault = StepReq sn req`, derive `goal_tm` via StepResCase -> T = F -> False!
        let refute_non_req = |cp: &mut CombProof<'_>, kind: u8, arg_tm: TermId, eq_step: Step| -> Result<Step, CombError> {
            let (fr_d, fq_d, ft_d, ff_d) = {
                let a = cp.arena_mut();
                let t_tm = holw_sdk::mk_c_true(a);
                let f_tm = crate::logic::mk_c_false(a);
                (
                    mk_lam(a, 80, tb, t_tm),
                    mk_lam_many(a, &[(81, st), (82, q)], f_tm),
                    mk_lam(a, 83, st, t_tm),
                    mk_lam(a, 84, fe, t_tm),
                )
            };
            let ctx = {
                let a = cp.arena_mut();
                let v = a.mk_fvar(85, sres_b);
                let cc = a.mk_const(C_STEP_RES_CASE, vec![st, q, tb, b]);
                let app = mk_app_many(a, cc, &[v, fr_d, fq_d, ft_d, ff_d]);
                mk_lam(a, 85, sres_b, app)
            };
            let rw = cp.rewrite_ctx(ctx, eq_step)?;
            let (r_l, b_l) = match kind {
                0 => (
                    use_step_res_case_ret(cp, step_res_case_ret, st, q, tb, b, arg_tm, fr_d, fq_d, ft_d, ff_d)?,
                    cp.beta(fr_d, arg_tm)?,
                ),
                1 => (
                    use_step_res_case_tau(cp, step_res_case_tau, st, q, tb, b, arg_tm, fr_d, fq_d, ft_d, ff_d)?,
                    cp.beta(ft_d, arg_tm)?,
                ),
                _ => (
                    use_step_res_case_fault(cp, step_res_case_fault, st, q, tb, b, arg_tm, fr_d, fq_d, ft_d, ff_d)?,
                    cp.beta(ff_d, arg_tm)?,
                ),
            };
            let r_r = use_step_res_case_req(cp, step_res_case_req, st, q, tb, b, sn, req, fr_d, fq_d, ft_d, ff_d)?;
            let b_r = cp.beta_reduce_n(fq_d, &[sn, req])?;
            let l_tr = cp.trans(r_l, b_l)?;
            let l_sym = cp.sym(l_tr)?;
            let t_eq_f = cp.trans_chain(&[l_sym, rw, r_r, b_r])?;
            let tr_s = cp.truth(l);
            let f_step = cp.eq_mp(t_eq_f, tr_s)?;
            cp.false_elim(l, f_step, goal_tm)
        };

        // Helper: use step_res_map_state_{ret,req,tau,fault}
        let use_map_lemma = |cp: &mut CombProof<'_>, h_lem: Hash, kind: u8, f_tm: TermId, arg1: TermId, arg2: Option<TermId>| -> Result<Step, CombError> {
            let concl = {
                let a = cp.arena_mut();
                let v0 = a.ty_var(0);
                let v1 = a.ty_var(1);
                let v2 = a.ty_var(2);
                let v3 = a.ty_var(3);
                let tres2 = ty_step_res(a, v3, v1, v2);
                let f_t = a.ty_fun(v0, v3);
                let vf = a.mk_fvar(0, f_t);
                let cm = a.mk_const(C_STEP_RES_MAP_STATE, vec![v0, v1, v2, v3]);
                match kind {
                    0 => {
                        let xr = a.mk_fvar(1, v2);
                        let c1 = a.mk_const(C_STEP_RET, vec![v0, v1, v2]);
                        let sr1 = a.mk_app(c1, xr);
                        let lhs = mk_app2(a, cm, vf, sr1);
                        let c2 = a.mk_const(C_STEP_RET, vec![v3, v1, v2]);
                        let rhs = a.mk_app(c2, xr);
                        a.mk_eq_typed(tres2, lhs, rhs)
                    }
                    1 => {
                        let xs = a.mk_fvar(1, v0);
                        let xq = a.mk_fvar(2, v1);
                        let c1 = a.mk_const(C_STEP_REQ, vec![v0, v1, v2]);
                        let sr1 = mk_app2(a, c1, xs, xq);
                        let lhs = mk_app2(a, cm, vf, sr1);
                        let fx = a.mk_app(vf, xs);
                        let c2 = a.mk_const(C_STEP_REQ, vec![v3, v1, v2]);
                        let rhs = mk_app2(a, c2, fx, xq);
                        a.mk_eq_typed(tres2, lhs, rhs)
                    }
                    2 => {
                        let xs = a.mk_fvar(1, v0);
                        let c1 = a.mk_const(C_STEP_TAU, vec![v0, v1, v2]);
                        let sr1 = a.mk_app(c1, xs);
                        let lhs = mk_app2(a, cm, vf, sr1);
                        let fx = a.mk_app(vf, xs);
                        let c2 = a.mk_const(C_STEP_TAU, vec![v3, v1, v2]);
                        let rhs = a.mk_app(c2, fx);
                        a.mk_eq_typed(tres2, lhs, rhs)
                    }
                    _ => {
                        let xev = a.mk_fvar(1, fe);
                        let c1 = a.mk_const(C_STEP_FAULT, vec![v0, v1, v2]);
                        let sr1 = a.mk_app(c1, xev);
                        let lhs = mk_app2(a, cm, vf, sr1);
                        let c2 = a.mk_const(C_STEP_FAULT, vec![v3, v1, v2]);
                        let rhs = a.mk_app(c2, xev);
                        a.mk_eq_typed(tres2, lhs, rhs)
                    }
                }
            };
            let f_t = cp.arena_mut().ty_fun(s2, st);
            let mut subst = vec![(0, f_t, f_tm)];
            match kind {
                0 => subst.push((1, tb, arg1)),
                1 => {
                    subst.push((1, s2, arg1));
                    if let Some(a2) = arg2 {
                        subst.push((2, q, a2));
                    }
                }
                2 => subst.push((1, s2, arg1)),
                _ => subst.push((1, fe, arg1)),
            }
            cp.use_lemma(h_lem, concl, vec![(0, s2), (1, q), (2, tb), (3, st)], subst)
        };

        // Helper: given `StepResMapState lift (step (k a_val) s2_val prep) = StepReq sn req`, prove `allow req`!
        let handle_ka_mapped = |cp: &mut CombProof<'_>, a_val: TermId, s2_val: TermId, lift_fn: TermId, eq_mapped: Step| -> Result<Step, CombError> {
            let ka_tm = cp.arena_mut().mk_app(k, a_val);
            let h_cka_raw = cp.forall_elim(l, h_ck_all, a_val)?;
            let u_cka = unfold_closed(cp, s2, tb, ka_tm)?;
            let h_cka = cp.eq_mp(u_cka, h_cka_raw)?;

            let ka_sr = {
                let a = cp.arena_mut();
                let c_st = a.mk_const(C_ITREE_STEP, vec![s2, q, p, tb]);
                let ms = a.mk_app(c_st, ka_tm);
                mk_app2(a, ms, s2_val, prep)
            };
            let sr_cases = {
                let concl = {
                    let a = cp.arena_mut();
                    let v0 = a.ty_var(0);
                    let v1 = a.ty_var(1);
                    let v2 = a.ty_var(2);
                    let tres = ty_step_res(a, v0, v1, v2);
                    let vsr = a.mk_fvar(0, tres);
                    let rv = a.mk_fvar(10, v2);
                    let sv = a.mk_fvar(11, v0);
                    let qv = a.mk_fvar(12, v1);
                    let ev = a.mk_fvar(13, fe);
                    let c_ret = a.mk_const(C_STEP_RET, vec![v0, v1, v2]);
                    let c_req = a.mk_const(C_STEP_REQ, vec![v0, v1, v2]);
                    let c_tau = a.mk_const(C_STEP_TAU, vec![v0, v1, v2]);
                    let c_flt = a.mk_const(C_STEP_FAULT, vec![v0, v1, v2]);
                    let a_ret = a.mk_app(c_ret, rv);
                    let a_req = mk_app2(a, c_req, sv, qv);
                    let a_tau = a.mk_app(c_tau, sv);
                    let a_flt = a.mk_app(c_flt, ev);
                    let eq_ret = a.mk_eq_typed(tres, vsr, a_ret);
                    let eq_req = a.mk_eq_typed(tres, vsr, a_req);
                    let eq_tau = a.mk_eq_typed(tres, vsr, a_tau);
                    let eq_flt = a.mk_eq_typed(tres, vsr, a_flt);
                    let e_ret = mk_c_exists(a, 10, v2, eq_ret);
                    let e_req_q = mk_c_exists(a, 12, v1, eq_req);
                    let e_req = mk_c_exists(a, 11, v0, e_req_q);
                    let e_tau = mk_c_exists(a, 11, v0, eq_tau);
                    let e_flt = mk_c_exists(a, 13, fe, eq_flt);
                    let o1 = mk_c_or(a, e_tau, e_flt);
                    let o2 = mk_c_or(a, e_req, o1);
                    mk_c_or(a, e_ret, o2)
                };
                let tres2 = ty_step_res(cp.arena_mut(), s2, q, tb);
                cp.use_lemma(step_res_cases, concl, vec![(0, s2), (1, q), (2, tb)], vec![(0, tres2, ka_sr)])?
            };
            let tres2 = ty_step_res(cp.arena_mut(), s2, q, tb);
            let (rb_c, s2_c, q2_c, ev2_c) = {
                let a = cp.arena_mut();
                (a.mk_fvar(50, tb), a.mk_fvar(51, s2), a.mk_fvar(52, q), a.mk_fvar(53, fe))
            };
            let (e_ret, e_req, e_tau, e_flt) = {
                let a = cp.arena_mut();
                let c_ret = a.mk_const(C_STEP_RET, vec![s2, q, tb]);
                let c_req = a.mk_const(C_STEP_REQ, vec![s2, q, tb]);
                let c_tau = a.mk_const(C_STEP_TAU, vec![s2, q, tb]);
                let c_flt = a.mk_const(C_STEP_FAULT, vec![s2, q, tb]);
                let a_ret = a.mk_app(c_ret, rb_c);
                let a_req = mk_app2(a, c_req, s2_c, q2_c);
                let a_tau = a.mk_app(c_tau, s2_c);
                let a_flt = a.mk_app(c_flt, ev2_c);
                (
                    a.mk_eq_typed(tres2, ka_sr, a_ret),
                    a.mk_eq_typed(tres2, ka_sr, a_req),
                    a.mk_eq_typed(tres2, ka_sr, a_tau),
                    a.mk_eq_typed(tres2, ka_sr, a_flt),
                )
            };
            let ex_ret = mk_c_exists(cp.arena_mut(), 50, tb, e_ret);
            let ex_req_q = mk_c_exists(cp.arena_mut(), 52, q, e_req);
            let ex_req = mk_c_exists(cp.arena_mut(), 51, s2, ex_req_q);
            let ex_tau = mk_c_exists(cp.arena_mut(), 51, s2, e_tau);
            let ex_flt = mk_c_exists(cp.arena_mut(), 53, fe, e_flt);
            let d_tf = mk_c_or(cp.arena_mut(), ex_tau, ex_flt);
            let d_rtf = mk_c_or(cp.arena_mut(), ex_req, d_tf);

            let map_fn_app = {
                let a = cp.arena_mut();
                let cm = a.mk_const(C_STEP_RES_MAP_STATE, vec![s2, q, tb, st]);
                a.mk_app(cm, lift_fn)
            };

            let br_ret = {
                let h_ex = cp.assume(ex_ret);
                let h_e = cp.assume(e_ret);
                let m1 = cp.app_eq(map_fn_app, h_e)?;
                let m2 = use_map_lemma(cp, step_res_map_state_ret, 0, lift_fn, rb_c, None)?;
                let m12 = cp.trans(m1, m2)?;
                let m12s = cp.sym(m12)?;
                let eq_s = cp.trans(m12s, eq_mapped)?;
                let g = refute_non_req(cp, 0, rb_c, eq_s)?;
                cp.exists_elim(l, h_ex, 50, tb, g)?
            };
            let br_req = {
                let h_ex_s = cp.assume(ex_req);
                let h_ex_q = cp.assume(ex_req_q);
                let h_e = cp.assume(e_req);
                let m1 = cp.app_eq(map_fn_app, h_e)?;
                let m2 = use_map_lemma(cp, step_res_map_state_req, 1, lift_fn, s2_c, Some(q2_c))?;
                let m12 = cp.trans(m1, m2)?;
                let m12s = cp.sym(m12)?;
                let eq_s = cp.trans(m12s, eq_mapped)?;
                let fx = cp.arena_mut().mk_app(lift_fn, s2_c);
                let eq_q = extract_req_eq(cp, fx, q2_c, eq_s)?;
                let cka_el = cp.forall_elim_many(l, h_cka, &[s2_val, prep, s2_c, q2_c])?;
                let h_al_q2 = cp.mp(l, cka_el, h_e)?;
                let rw_al = cp.app_eq(allow, eq_q)?;
                let g = cp.eq_mp(rw_al, h_al_q2)?;
                let g_q = cp.exists_elim(l, h_ex_q, 52, q, g)?;
                cp.exists_elim(l, h_ex_s, 51, s2, g_q)?
            };
            let br_tau = {
                let h_ex = cp.assume(ex_tau);
                let h_e = cp.assume(e_tau);
                let m1 = cp.app_eq(map_fn_app, h_e)?;
                let m2 = use_map_lemma(cp, step_res_map_state_tau, 2, lift_fn, s2_c, None)?;
                let m12 = cp.trans(m1, m2)?;
                let m12s = cp.sym(m12)?;
                let eq_s = cp.trans(m12s, eq_mapped)?;
                let fx = cp.arena_mut().mk_app(lift_fn, s2_c);
                let g = refute_non_req(cp, 1, fx, eq_s)?;
                cp.exists_elim(l, h_ex, 51, s2, g)?
            };
            let br_flt = {
                let h_ex = cp.assume(ex_flt);
                let h_e = cp.assume(e_flt);
                let m1 = cp.app_eq(map_fn_app, h_e)?;
                let m2 = use_map_lemma(cp, step_res_map_state_fault, 3, lift_fn, ev2_c, None)?;
                let m12 = cp.trans(m1, m2)?;
                let m12s = cp.sym(m12)?;
                let eq_s = cp.trans(m12s, eq_mapped)?;
                let g = refute_non_req(cp, 2, ev2_c, eq_s)?;
                cp.exists_elim(l, h_ex, 53, fe, g)?
            };
            let a_dtf = cp.assume(d_tf);
            let o1 = or_elim_disch(cp, l, a_dtf, ex_tau, br_tau, ex_flt, br_flt)?;
            let a_drtf = cp.assume(d_rtf);
            let o2 = or_elim_disch(cp, l, a_drtf, ex_req, br_req, d_tf, o1)?;
            or_elim_disch(cp, l, sr_cases, ex_ret, br_ret, d_rtf, o2)
        };

        // Unfold `ITreeStep (itree_bind m k) sv prep` -> `sum_case sv step_inl step_inr`!
        let (step_bind_eq, step_inl_tm, step_inr_tm) = {
            let u_bind = {
                let concl = {
                    let a = cp.arena_mut();
                    let v0 = a.ty_var(0);
                    let v1 = a.ty_var(1);
                    let v2 = a.ty_var(2);
                    let v3 = a.ty_var(3);
                    let v4 = a.ty_var(4);
                    let v5 = a.ty_var(5);
                    let o_p = ty_option(a, v3);
                    let m1_ty = ty_itree(a, v0, v2, v3, v4);
                    let m2_ty = ty_itree(a, v1, v2, v3, v5);
                    let k_ty = a.ty_fun(v4, m2_ty);
                    let as2 = ty_pair(a, v4, v1);
                    let st_v = ty_sum(a, v0, as2);
                    let sb = ty_step_res(a, st_v, v2, v5);
                    let res_ty = ty_itree(a, st_v, v2, v3, v5);
                    let x0 = a.mk_fvar(0, m1_ty);
                    let x1 = a.mk_fvar(1, k_ty);
                    let c_bind = a.mk_const(C_ITREE_BIND, vec![v0, v1, v2, v3, v4, v5]);
                    let lhs = mk_app2(a, c_bind, x0, x1);
                    let ci0 = a.mk_const(C_ITREE_INIT, vec![v0, v2, v3, v4]);
                    let m_init = a.mk_app(ci0, x0);
                    let cr0 = a.mk_const(C_ITREE_RECOVER, vec![v0, v2, v3, v4]);
                    let m_rec = a.mk_app(cr0, x0);
                    let cs0 = a.mk_const(C_ITREE_STEP, vec![v0, v2, v3, v4]);
                    let m_step = a.mk_app(cs0, x0);
                    let init_st = mk_inl(a, v0, as2, m_init);
                    let z1 = a.mk_fvar(10, v0);
                    let pr = a.mk_fvar(11, as2);
                    let pr_a = mk_fst(a, v4, v1, pr);
                    let pr_s2 = mk_snd(a, v4, v1, pr);
                    let k_pra = a.mk_app(x1, pr_a);
                    let cr1 = a.mk_const(C_ITREE_RECOVER, vec![v1, v2, v3, v5]);
                    let ka_rec = a.mk_app(cr1, k_pra);
                    let mz1 = a.mk_app(m_rec, z1);
                    let inl_mz1 = mk_inl(a, v0, as2, mz1);
                    let rec_inl = mk_lam(a, 10, v0, inl_mz1);
                    let kr2 = a.mk_app(ka_rec, pr_s2);
                    let pr_kr = mk_pair(a, v4, v1, pr_a, kr2);
                    let inr_kr = mk_inr(a, v0, as2, pr_kr);
                    let rec_inr = mk_lam(a, 11, as2, inr_kr);
                    let sv_b = a.mk_fvar(12, st_v);
                    let sc_rec = mk_sum_case(a, v0, as2, st_v, sv_b, rec_inl, rec_inr);
                    let rec_fn = mk_lam(a, 12, st_v, sc_rec);
                    let prp = a.mk_fvar(13, o_p);
                    let av = a.mk_fvar(14, v4);
                    let x2v = a.mk_fvar(15, v1);
                    let pr_ax = mk_pair(a, v4, v1, av, x2v);
                    let inr_ax = mk_inr(a, v0, as2, pr_ax);
                    let lift_a = mk_lam(a, 15, v1, inr_ax);
                    let ka = a.mk_app(x1, av);
                    let ci1 = a.mk_const(C_ITREE_INIT, vec![v1, v2, v3, v5]);
                    let ka_in = a.mk_app(ci1, ka);
                    let cs1 = a.mk_const(C_ITREE_STEP, vec![v1, v2, v3, v5]);
                    let ka_st = a.mk_app(cs1, ka);
                    let ka_first = mk_app2(a, ka_st, ka_in, prp);
                    let c_map = a.mk_const(C_STEP_RES_MAP_STATE, vec![v1, v2, v5, st_v]);
                    let map_ka = mk_app2(a, c_map, lift_a, ka_first);
                    let on_m_ret = mk_lam(a, 14, v4, map_ka);
                    let x1n = a.mk_fvar(16, v0);
                    let qv = a.mk_fvar(17, v2);
                    let inl_x1n = mk_inl(a, v0, as2, x1n);
                    let c_rqb = a.mk_const(C_STEP_REQ, vec![st_v, v2, v5]);
                    let rqb = mk_app2(a, c_rqb, inl_x1n, qv);
                    let on_m_req = mk_lam_many(a, &[(16, v0), (17, v2)], rqb);
                    let c_tb = a.mk_const(C_STEP_TAU, vec![st_v, v2, v5]);
                    let tb_a = a.mk_app(c_tb, inl_x1n);
                    let on_m_tau = mk_lam(a, 16, v0, tb_a);
                    let on_m_flt = a.mk_const(C_STEP_FAULT, vec![st_v, v2, v5]);
                    let ms_z1 = mk_app2(a, m_step, z1, prp);
                    let c_sc = a.mk_const(C_STEP_RES_CASE, vec![v0, v2, v4, sb]);
                    let inl_b = mk_app_many(a, c_sc, &[ms_z1, on_m_ret, on_m_req, on_m_tau, on_m_flt]);
                    let step_inl = mk_lam(a, 10, v0, inl_b);
                    let pr_px = mk_pair(a, v4, v1, pr_a, x2v);
                    let inr_px = mk_inr(a, v0, as2, pr_px);
                    let lift_pr = mk_lam(a, 15, v1, inr_px);
                    let kpra_st = a.mk_app(cs1, k_pra);
                    let kpra_sr = mk_app2(a, kpra_st, pr_s2, prp);
                    let inr_b = mk_app2(a, c_map, lift_pr, kpra_sr);
                    let step_inr = mk_lam(a, 11, as2, inr_b);
                    let sc_st = mk_sum_case(a, v0, as2, sb, sv_b, step_inl, step_inr);
                    let step_fn = mk_lam_many(a, &[(12, st_v), (13, o_p)], sc_st);
                    let c_mk = a.mk_const(C_MK_ITREE, vec![st_v, v2, v3, v5]);
                    let rhs = mk_app3(a, c_mk, init_st, rec_fn, step_fn);
                    a.mk_eq_typed(res_ty, lhs, rhs)
                };
                let m1_ty = ty_itree(cp.arena_mut(), s1, q, p, ta);
                let m2_ty = ty_itree(cp.arena_mut(), s2, q, p, tb);
                let k_ty = cp.arena_mut().ty_fun(ta, m2_ty);
                cp.use_lemma(
                    itree_bind_unfold,
                    concl,
                    vec![(0, s1), (1, s2), (2, q), (3, p), (4, ta), (5, tb)],
                    vec![(0, m1_ty, m), (1, k_ty, k)],
                )?
            };
            // Extract init_st, rec_fn, step_fn from RHS of u_bind
            let rhs_mk = match cp.arena().terms.get(u_bind.concl)?.clone() {
                holw_core::hol::TermKind::App(_, rhs) => rhs,
                _ => return Err(CombError::Rule("expected eq in u_bind")),
            };
            let mut cur = rhs_mk;
            let mut mk_args = Vec::with_capacity(3);
            for _ in 0..3 {
                match cp.arena().terms.get(cur)?.clone() {
                    holw_core::hol::TermKind::App(f, arg) => {
                        mk_args.push(arg);
                        cur = f;
                    }
                    _ => return Err(CombError::Rule("expected 3-arg MkITree")),
                }
            }
            let (init_st, rec_fn, step_fn) = (mk_args[2], mk_args[1], mk_args[0]);
            let c_st = cp.arena_mut().mk_const(C_ITREE_STEP, vec![st, q, p, tb]);
            let s1_eq = cp.app_eq(c_st, u_bind)?;
            let s2_eq = {
                let concl = {
                    let a = cp.arena_mut();
                    let v0 = a.ty_var(0);
                    let v1 = a.ty_var(1);
                    let v2 = a.ty_var(2);
                    let v3 = a.ty_var(3);
                    let o_p = ty_option(a, v2);
                    let r_ty = a.ty_fun(v0, v0);
                    let sr = ty_step_res(a, v0, v1, v3);
                    let s_ty = ty_fun_many(a, &[v0, o_p], sr);
                    let x0 = a.mk_fvar(0, v0);
                    let x1 = a.mk_fvar(1, r_ty);
                    let x2 = a.mk_fvar(2, s_ty);
                    let c_mk = a.mk_const(C_MK_ITREE, vec![v0, v1, v2, v3]);
                    let mk = mk_app3(a, c_mk, x0, x1, x2);
                    let c_st = a.mk_const(C_ITREE_STEP, vec![v0, v1, v2, v3]);
                    let lhs = a.mk_app(c_st, mk);
                    a.mk_eq_typed(s_ty, lhs, x2)
                };
                let r_ty = cp.arena_mut().ty_fun(st, st);
                let s_ty = ty_fun_many(cp.arena_mut(), &[st, opt_p], sres_b);
                cp.use_lemma(
                    itree_step_mk,
                    concl,
                    vec![(0, st), (1, q), (2, p), (3, tb)],
                    vec![(0, st, init_st), (1, r_ty, rec_fn), (2, s_ty, step_fn)],
                )?
            };
            let st_fn_eq = cp.trans(s1_eq, s2_eq)?;
            let r_sv = cp.refl(sv)?;
            let r_pr = cp.refl(prep)?;
            let app1 = cp.mk_comb(st_fn_eq, r_sv)?;
            let app2 = cp.mk_comb(app1, r_pr)?;
            let b_st = cp.beta_reduce_n(step_fn, &[sv, prep])?;
            let full_eq = cp.trans(app2, b_st)?;
            // Extract step_inl_tm and step_inr_tm from RHS of full_eq (`sum_case sv step_inl step_inr`)
            let sc_tm = match cp.arena().terms.get(full_eq.concl)?.clone() {
                holw_core::hol::TermKind::App(_, rhs) => rhs,
                _ => return Err(CombError::Rule("expected eq in full_eq")),
            };
            let (step_inl_tm, step_inr_tm) = match cp.arena().terms.get(sc_tm)?.clone() {
                holw_core::hol::TermKind::App(f, inr_f) => match cp.arena().terms.get(f)?.clone() {
                    holw_core::hol::TermKind::App(_, inl_f) => (inl_f, inr_f),
                    _ => return Err(CombError::Rule("expected sum_case")),
                },
                _ => return Err(CombError::Rule("expected sum_case")),
            };
            (full_eq, step_inl_tm, step_inr_tm)
        };

        // Case split `sv : Sum s1 (Pair ta s2)` via sum_cases_step
        let sv_cases = sum_cases_step(cp, pc, s1, a_s2, sv)?;
        let (x1_v, pr_v) = {
            let a = cp.arena_mut();
            (a.mk_fvar(30, s1), a.mk_fvar(31, a_s2))
        };
        let eq_sv_inl = {
            let t = mk_inl(cp.arena_mut(), s1, a_s2, x1_v);
            cp.arena_mut().mk_eq_typed(st, sv, t)
        };
        let eq_sv_inr = {
            let t = mk_inr(cp.arena_mut(), s1, a_s2, pr_v);
            cp.arena_mut().mk_eq_typed(st, sv, t)
        };
        let ex_sv_inl = mk_c_exists(cp.arena_mut(), 30, s1, eq_sv_inl);
        let ex_sv_inr = mk_c_exists(cp.arena_mut(), 31, a_s2, eq_sv_inr);

        let sc_c = cp.arena_mut().mk_const(crate::proof_combinators::C_SUM_CASE, vec![s1, a_s2, sres_b]);

        // Branch A: sv = Inl x1_v
        let br_inl = {
            let h_ex = cp.assume(ex_sv_inl);
            let h_eq_sv = cp.assume(eq_sv_inl);
            let r_l = cp.refl(step_inl_tm)?;
            let r_r = cp.refl(step_inr_tm)?;
            let rw_sc = cp.app_many_eq(sc_c, &[h_eq_sv, r_l, r_r])?;
            let red_sc = sum_case_inl_step(cp, pc, s1, a_s2, sres_b, step_inl_tm, step_inr_tm, x1_v)?;
            let b_inl = cp.beta(step_inl_tm, x1_v)?;
            let lhs_eq = cp.trans_chain(&[step_bind_eq, rw_sc, red_sc, b_inl])?;
            let lhs_s = cp.sym(lhs_eq)?;
            let eq_m_case = cp.trans(lhs_s, h_eq_bind)?;

            // Extract the 4 branches of `StepResCase (step m x1_v prep) on_m_ret on_m_req on_m_tau on_m_flt`
            let case_lhs = match cp.arena().terms.get(eq_m_case.concl)?.clone() {
                holw_core::hol::TermKind::App(f, _) => match cp.arena().terms.get(f)?.clone() {
                    holw_core::hol::TermKind::App(_, lhs) => lhs,
                    _ => return Err(CombError::Rule("expected eq lhs")),
                },
                _ => return Err(CombError::Rule("expected eq lhs")),
            };
            let (on_m_ret, on_m_req, on_m_tau, on_m_flt) = extract_step_res_case_branches(cp.arena(), case_lhs)?;

            let m_sr = {
                let a = cp.arena_mut();
                let c_st = a.mk_const(C_ITREE_STEP, vec![s1, q, p, ta]);
                let ms = a.mk_app(c_st, m);
                mk_app2(a, ms, x1_v, prep)
            };
            let m_cases = {
                let concl = {
                    let a = cp.arena_mut();
                    let v0 = a.ty_var(0);
                    let v1 = a.ty_var(1);
                    let v2 = a.ty_var(2);
                    let tres = ty_step_res(a, v0, v1, v2);
                    let vsr = a.mk_fvar(0, tres);
                    let rv = a.mk_fvar(10, v2);
                    let sv0 = a.mk_fvar(11, v0);
                    let qv = a.mk_fvar(12, v1);
                    let ev = a.mk_fvar(13, fe);
                    let c_ret = a.mk_const(C_STEP_RET, vec![v0, v1, v2]);
                    let c_req = a.mk_const(C_STEP_REQ, vec![v0, v1, v2]);
                    let c_tau = a.mk_const(C_STEP_TAU, vec![v0, v1, v2]);
                    let c_flt = a.mk_const(C_STEP_FAULT, vec![v0, v1, v2]);
                    let a_ret = a.mk_app(c_ret, rv);
                    let a_req = mk_app2(a, c_req, sv0, qv);
                    let a_tau = a.mk_app(c_tau, sv0);
                    let a_flt = a.mk_app(c_flt, ev);
                    let eq_ret = a.mk_eq_typed(tres, vsr, a_ret);
                    let eq_req = a.mk_eq_typed(tres, vsr, a_req);
                    let eq_tau = a.mk_eq_typed(tres, vsr, a_tau);
                    let eq_flt = a.mk_eq_typed(tres, vsr, a_flt);
                    let e_ret = mk_c_exists(a, 10, v2, eq_ret);
                    let e_req_q = mk_c_exists(a, 12, v1, eq_req);
                    let e_req = mk_c_exists(a, 11, v0, e_req_q);
                    let e_tau = mk_c_exists(a, 11, v0, eq_tau);
                    let e_flt = mk_c_exists(a, 13, fe, eq_flt);
                    let o1 = mk_c_or(a, e_tau, e_flt);
                    let o2 = mk_c_or(a, e_req, o1);
                    mk_c_or(a, e_ret, o2)
                };
                let tres1 = ty_step_res(cp.arena_mut(), s1, q, ta);
                cp.use_lemma(step_res_cases, concl, vec![(0, s1), (1, q), (2, ta)], vec![(0, tres1, m_sr)])?
            };
            let tres1 = ty_step_res(cp.arena_mut(), s1, q, ta);
            let (av_c, s1_c, q1_c, ev1_c) = {
                let a = cp.arena_mut();
                (a.mk_fvar(40, ta), a.mk_fvar(41, s1), a.mk_fvar(42, q), a.mk_fvar(43, fe))
            };
            let (e_ret, e_req, e_tau, e_flt) = {
                let a = cp.arena_mut();
                let c_ret = a.mk_const(C_STEP_RET, vec![s1, q, ta]);
                let c_req = a.mk_const(C_STEP_REQ, vec![s1, q, ta]);
                let c_tau = a.mk_const(C_STEP_TAU, vec![s1, q, ta]);
                let c_flt = a.mk_const(C_STEP_FAULT, vec![s1, q, ta]);
                let a_ret = a.mk_app(c_ret, av_c);
                let a_req = mk_app2(a, c_req, s1_c, q1_c);
                let a_tau = a.mk_app(c_tau, s1_c);
                let a_flt = a.mk_app(c_flt, ev1_c);
                (
                    a.mk_eq_typed(tres1, m_sr, a_ret),
                    a.mk_eq_typed(tres1, m_sr, a_req),
                    a.mk_eq_typed(tres1, m_sr, a_tau),
                    a.mk_eq_typed(tres1, m_sr, a_flt),
                )
            };
            let ex_ret = mk_c_exists(cp.arena_mut(), 40, ta, e_ret);
            let ex_req_q = mk_c_exists(cp.arena_mut(), 42, q, e_req);
            let ex_req = mk_c_exists(cp.arena_mut(), 41, s1, ex_req_q);
            let ex_tau = mk_c_exists(cp.arena_mut(), 41, s1, e_tau);
            let ex_flt = mk_c_exists(cp.arena_mut(), 43, fe, e_flt);
            let d_tf = mk_c_or(cp.arena_mut(), ex_tau, ex_flt);
            let d_rtf = mk_c_or(cp.arena_mut(), ex_req, d_tf);

            let rw_m_case = |cp: &mut CombProof<'_>, eq_sr: Step| -> Result<Step, CombError> {
                let ctx = {
                    let a = cp.arena_mut();
                    let v = a.mk_fvar(86, tres1);
                    let cc = a.mk_const(C_STEP_RES_CASE, vec![s1, q, ta, sres_b]);
                    let app = mk_app_many(a, cc, &[v, on_m_ret, on_m_req, on_m_tau, on_m_flt]);
                    mk_lam(a, 86, tres1, app)
                };
                cp.rewrite_ctx(ctx, eq_sr)
            };

            let c_ret = {
                let h_ex = cp.assume(ex_ret);
                let h_e = cp.assume(e_ret);
                let rw = rw_m_case(cp, h_e)?;
                let red = use_step_res_case_ret(cp, step_res_case_ret, s1, q, ta, sres_b, av_c, on_m_ret, on_m_req, on_m_tau, on_m_flt)?;
                let bt = cp.beta(on_m_ret, av_c)?;
                let tc = cp.trans_chain(&[rw, red, bt])?;
                let tcs = cp.sym(tc)?;
                let eq_mapped = cp.trans(tcs, eq_m_case)?;
                let (ka_init, lift_a) = {
                    let a = cp.arena_mut();
                    let ka = a.mk_app(k, av_c);
                    let ci = a.mk_const(C_ITREE_INIT, vec![s2, q, p, tb]);
                    let ka_init = a.mk_app(ci, ka);
                    let x2v = a.mk_fvar(15, s2);
                    let pr_a = mk_pair(a, ta, s2, av_c, x2v);
                    let inr_a = mk_inr(a, s1, a_s2, pr_a);
                    let lift_a = mk_lam(a, 15, s2, inr_a);
                    (ka_init, lift_a)
                };
                let g = handle_ka_mapped(cp, av_c, ka_init, lift_a, eq_mapped)?;
                cp.exists_elim(l, h_ex, 40, ta, g)?
            };
            let c_req = {
                let h_ex_s = cp.assume(ex_req);
                let h_ex_q = cp.assume(ex_req_q);
                let h_e = cp.assume(e_req);
                let rw = rw_m_case(cp, h_e)?;
                let red = use_step_res_case_req(cp, step_res_case_req, s1, q, ta, sres_b, s1_c, q1_c, on_m_ret, on_m_req, on_m_tau, on_m_flt)?;
                let bt = cp.beta_reduce_n(on_m_req, &[s1_c, q1_c])?;
                let tc = cp.trans_chain(&[rw, red, bt])?;
                let tcs = cp.sym(tc)?;
                let eq_s = cp.trans(tcs, eq_m_case)?;
                let inl_s1 = mk_inl(cp.arena_mut(), s1, a_s2, s1_c);
                let eq_q = extract_req_eq(cp, inl_s1, q1_c, eq_s)?;
                let cm_el = cp.forall_elim_many(l, h_cm, &[x1_v, prep, s1_c, q1_c])?;
                let h_al_q1 = cp.mp(l, cm_el, h_e)?;
                let rw_al = cp.app_eq(allow, eq_q)?;
                let g = cp.eq_mp(rw_al, h_al_q1)?;
                let g_q = cp.exists_elim(l, h_ex_q, 42, q, g)?;
                cp.exists_elim(l, h_ex_s, 41, s1, g_q)?
            };
            let c_tau = {
                let h_ex = cp.assume(ex_tau);
                let h_e = cp.assume(e_tau);
                let rw = rw_m_case(cp, h_e)?;
                let red = use_step_res_case_tau(cp, step_res_case_tau, s1, q, ta, sres_b, s1_c, on_m_ret, on_m_req, on_m_tau, on_m_flt)?;
                let bt = cp.beta(on_m_tau, s1_c)?;
                let tc = cp.trans_chain(&[rw, red, bt])?;
                let tcs = cp.sym(tc)?;
                let eq_s = cp.trans(tcs, eq_m_case)?;
                let inl_s1 = mk_inl(cp.arena_mut(), s1, a_s2, s1_c);
                let g = refute_non_req(cp, 1, inl_s1, eq_s)?;
                cp.exists_elim(l, h_ex, 41, s1, g)?
            };
            let c_flt = {
                let h_ex = cp.assume(ex_flt);
                let h_e = cp.assume(e_flt);
                let rw = rw_m_case(cp, h_e)?;
                let red = use_step_res_case_fault(cp, step_res_case_fault, s1, q, ta, sres_b, ev1_c, on_m_ret, on_m_req, on_m_tau, on_m_flt)?;
                let tc = cp.trans(rw, red)?;
                let tcs = cp.sym(tc)?;
                let eq_s = cp.trans(tcs, eq_m_case)?;
                let g = refute_non_req(cp, 2, ev1_c, eq_s)?;
                cp.exists_elim(l, h_ex, 43, fe, g)?
            };
            let a_dtf = cp.assume(d_tf);
            let o1 = or_elim_disch(cp, l, a_dtf, ex_tau, c_tau, ex_flt, c_flt)?;
            let a_drtf = cp.assume(d_rtf);
            let o2 = or_elim_disch(cp, l, a_drtf, ex_req, c_req, d_tf, o1)?;
            let g_m = or_elim_disch(cp, l, m_cases, ex_ret, c_ret, d_rtf, o2)?;
            cp.exists_elim(l, h_ex, 30, s1, g_m)?
        };

        // Branch B: sv = Inr pr_v
        let br_inr = {
            let h_ex = cp.assume(ex_sv_inr);
            let h_eq_sv = cp.assume(eq_sv_inr);
            let r_l = cp.refl(step_inl_tm)?;
            let r_r = cp.refl(step_inr_tm)?;
            let rw_sc = cp.app_many_eq(sc_c, &[h_eq_sv, r_l, r_r])?;
            let red_sc = sum_case_inr_step(cp, pc, s1, a_s2, sres_b, step_inl_tm, step_inr_tm, pr_v)?;
            let b_inr = cp.beta(step_inr_tm, pr_v)?;
            let lhs_eq = cp.trans_chain(&[step_bind_eq, rw_sc, red_sc, b_inr])?;
            let lhs_s = cp.sym(lhs_eq)?;
            let eq_mapped = cp.trans(lhs_s, h_eq_bind)?;
            let (pr_a, pr_s2, lift_pr) = {
                let a = cp.arena_mut();
                let pr_a = mk_fst(a, ta, s2, pr_v);
                let pr_s2 = mk_snd(a, ta, s2, pr_v);
                let x2v = a.mk_fvar(15, s2);
                let pr_p = mk_pair(a, ta, s2, pr_a, x2v);
                let inr_p = mk_inr(a, s1, a_s2, pr_p);
                let lift_pr = mk_lam(a, 15, s2, inr_p);
                (pr_a, pr_s2, lift_pr)
            };
            let g = handle_ka_mapped(cp, pr_a, pr_s2, lift_pr, eq_mapped)?;
            cp.exists_elim(l, h_ex, 31, a_s2, g)?
        };

        let g_al = or_elim_disch(cp, l, sv_cases, ex_sv_inl, br_inl, ex_sv_inr, br_inr)?;
        let imp = cp.disch(l, eq_hyp_tm, g_al)?;
        let fa = cp.forall_intro_many(l, &[(20, st), (21, opt_p), (22, st), (23, q)], imp)?;
        let u_cb = unfold_closed(cp, st, tb, bind_mk)?;
        let g_cb = cp.eq_mp_rev(u_cb, fa)?;
        cp.disch_many(l, &[closed_m_tm, closed_k_tm], g_cb)
    })?;

    // 2. mine_blocks_fs_write: ¬(MineAllowPred (ReqFsWrite a0 a1 a2 pl))
    let mine_blocks_fs_write = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (b8, b32, b64, bytes, req_ty, a0, a1, a2, pl, tag_w, req_tm, mk_tm, allow_tm) = {
            let a = cp.arena_mut();
            let b8 = ty_bv8(a);
            let b32 = ty_bv32(a);
            let b64 = ty_bv64(a);
            let bytes = ty_bytes(a);
            let req_ty = ty_eff_req(a);
            let a0 = a.mk_fvar(0, b64);
            let a1 = a.mk_fvar(1, b64);
            let a2 = a.mk_fvar(2, b32);
            let pl = a.mk_fvar(3, bytes);
            let tag_w = a.mk_const(C_TAG_FS_WRITE, Vec::new());
            let c_rw = a.mk_const(C_REQ_FS_WRITE, Vec::new());
            let req_tm = mk_app_many(a, c_rw, &[a0, a1, a2, pl]);
            let c_mk = a.mk_const(C_MK_EFF_REQ, Vec::new());
            let mk_tm = mk_app_many(a, c_mk, &[tag_w, a0, a1, a2, pl]);
            let c_ma = a.mk_const(C_MINE_ALLOW_PRED, Vec::new());
            let allow_tm = a.mk_app(c_ma, req_tm);
            (b8, b32, b64, bytes, req_ty, a0, a1, a2, pl, tag_w, req_tm, mk_tm, allow_tm)
        };
        let u_ma = {
            let concl = {
                let a = cp.arena_mut();
                let b = a.ty_bool();
                let x = a.mk_fvar(0, req_ty);
                let c_ma = a.mk_const(C_MINE_ALLOW_PRED, Vec::new());
                let lhs = a.mk_app(c_ma, x);
                let c_tg = a.mk_const(C_EFF_REQ_TAG, Vec::new());
                let tag = a.mk_app(c_tg, x);
                let c_a0 = a.mk_const(C_EFF_REQ_ARG0, Vec::new());
                let arg0 = a.mk_app(c_a0, x);
                let tw = a.mk_const(C_TAG_FS_WRITE, Vec::new());
                let eq_w = a.mk_eq_typed(b8, tag, tw);
                let nw = mk_c_not(a, eq_w);
                let ts = a.mk_const(C_TAG_PROC_SPAWN_TCB, Vec::new());
                let eq_s = a.mk_eq_typed(b8, tag, ts);
                let kl = a.mk_const(C_PROC_SPAWN_LAUNCHER, Vec::new());
                let eq_l = a.mk_eq_typed(b64, arg0, kl);
                let sp = mk_c_and(a, eq_s, eq_l);
                let nl = mk_c_not(a, sp);
                let rhs = mk_c_and(a, nw, nl);
                a.mk_eq_typed(b, lhs, rhs)
            };
            cp.use_lemma(mine_allow_pred_unfold, concl, vec![], vec![(0, req_ty, req_tm)])?
        };
        let def_rw = {
            let concl = {
                let a = cp.arena_mut();
                let x0 = a.mk_fvar(0, b64);
                let x1 = a.mk_fvar(1, b64);
                let x2 = a.mk_fvar(2, b32);
                let x3 = a.mk_fvar(3, bytes);
                let f_ty = ty_fun_many(a, &[b64, b64, b32, bytes], req_ty);
                let lhs = a.mk_const(C_REQ_FS_WRITE, Vec::new());
                let c_mk = a.mk_const(C_MK_EFF_REQ, Vec::new());
                let body = mk_app_many(a, c_mk, &[tag_w, x0, x1, x2, x3]);
                let rhs = mk_lam_many(a, &[(0, b64), (1, b64), (2, b32), (3, bytes)], body);
                a.mk_eq_typed(f_ty, lhs, rhs)
            };
            cp.ref_thm(req_fs_write_def, concl)
        };
        let req_eq_mk = cp.unfold_const_app(def_rw, &[a0, a1, a2, pl])?;
        let c_tag = cp.arena_mut().mk_const(C_EFF_REQ_TAG, Vec::new());
        let tag_eq1 = cp.app_eq(c_tag, req_eq_mk)?;
        let tag_eq2 = {
            let concl = {
                let a = cp.arena_mut();
                let x0 = a.mk_fvar(0, b8);
                let x1 = a.mk_fvar(1, b64);
                let x2 = a.mk_fvar(2, b64);
                let x3 = a.mk_fvar(3, b32);
                let x4 = a.mk_fvar(4, bytes);
                let c_mk = a.mk_const(C_MK_EFF_REQ, Vec::new());
                let mk = mk_app_many(a, c_mk, &[x0, x1, x2, x3, x4]);
                let c_tg = a.mk_const(C_EFF_REQ_TAG, Vec::new());
                let lhs = a.mk_app(c_tg, mk);
                a.mk_eq_typed(b8, lhs, x0)
            };
            cp.use_lemma(
                eff_req_rec.proj_mk[0],
                concl,
                vec![],
                vec![(0, b8, tag_w), (1, b64, a0), (2, b64, a1), (3, b32, a2), (4, bytes, pl)],
            )?
        };
        let tag_eq = cp.trans(tag_eq1, tag_eq2)?;
        let h_al = cp.assume(allow_tm);
        let h_u = cp.eq_mp(u_ma, h_al)?;
        let h_nw = cp.conj_l(l, h_u)?;
        let f_step = cp.not_elim(l, h_nw, tag_eq)?;
        let _ = mk_tm;
        cp.not_intro(l, allow_tm, f_step)
    })?;

    // 3. mine_blocks_proc_spawn_launcher: ¬(MineAllowPred (ReqProcSpawnTcb ProcSpawnLauncher a1 a2 pl))
    let mine_blocks_proc_spawn_launcher = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (b8, b32, b64, bytes, req_ty, k_l, a1, a2, pl, tag_s, req_tm, allow_tm) = {
            let a = cp.arena_mut();
            let b8 = ty_bv8(a);
            let b32 = ty_bv32(a);
            let b64 = ty_bv64(a);
            let bytes = ty_bytes(a);
            let req_ty = ty_eff_req(a);
            let k_l = a.mk_const(C_PROC_SPAWN_LAUNCHER, Vec::new());
            let a1 = a.mk_fvar(1, b64);
            let a2 = a.mk_fvar(2, b32);
            let pl = a.mk_fvar(3, bytes);
            let tag_s = a.mk_const(C_TAG_PROC_SPAWN_TCB, Vec::new());
            let c_sp = a.mk_const(C_REQ_PROC_SPAWN_TCB, Vec::new());
            let req_tm = mk_app_many(a, c_sp, &[k_l, a1, a2, pl]);
            let c_ma = a.mk_const(C_MINE_ALLOW_PRED, Vec::new());
            let allow_tm = a.mk_app(c_ma, req_tm);
            (b8, b32, b64, bytes, req_ty, k_l, a1, a2, pl, tag_s, req_tm, allow_tm)
        };
        let u_ma = {
            let concl = {
                let a = cp.arena_mut();
                let b = a.ty_bool();
                let x = a.mk_fvar(0, req_ty);
                let c_ma = a.mk_const(C_MINE_ALLOW_PRED, Vec::new());
                let lhs = a.mk_app(c_ma, x);
                let c_tg = a.mk_const(C_EFF_REQ_TAG, Vec::new());
                let tag = a.mk_app(c_tg, x);
                let c_a0 = a.mk_const(C_EFF_REQ_ARG0, Vec::new());
                let arg0 = a.mk_app(c_a0, x);
                let tw = a.mk_const(C_TAG_FS_WRITE, Vec::new());
                let eq_w = a.mk_eq_typed(b8, tag, tw);
                let nw = mk_c_not(a, eq_w);
                let ts = a.mk_const(C_TAG_PROC_SPAWN_TCB, Vec::new());
                let eq_s = a.mk_eq_typed(b8, tag, ts);
                let kl = a.mk_const(C_PROC_SPAWN_LAUNCHER, Vec::new());
                let eq_l = a.mk_eq_typed(b64, arg0, kl);
                let sp = mk_c_and(a, eq_s, eq_l);
                let nl = mk_c_not(a, sp);
                let rhs = mk_c_and(a, nw, nl);
                a.mk_eq_typed(b, lhs, rhs)
            };
            cp.use_lemma(mine_allow_pred_unfold, concl, vec![], vec![(0, req_ty, req_tm)])?
        };
        let def_sp = {
            let concl = {
                let a = cp.arena_mut();
                let x0 = a.mk_fvar(0, b64);
                let x1 = a.mk_fvar(1, b64);
                let x2 = a.mk_fvar(2, b32);
                let x3 = a.mk_fvar(3, bytes);
                let f_ty = ty_fun_many(a, &[b64, b64, b32, bytes], req_ty);
                let lhs = a.mk_const(C_REQ_PROC_SPAWN_TCB, Vec::new());
                let c_mk = a.mk_const(C_MK_EFF_REQ, Vec::new());
                let body = mk_app_many(a, c_mk, &[tag_s, x0, x1, x2, x3]);
                let rhs = mk_lam_many(a, &[(0, b64), (1, b64), (2, b32), (3, bytes)], body);
                a.mk_eq_typed(f_ty, lhs, rhs)
            };
            cp.ref_thm(req_proc_spawn_def, concl)
        };
        let req_eq_mk = cp.unfold_const_app(def_sp, &[k_l, a1, a2, pl])?;
        let c_tag = cp.arena_mut().mk_const(C_EFF_REQ_TAG, Vec::new());
        let tag_eq1 = cp.app_eq(c_tag, req_eq_mk)?;
        let tag_eq2 = {
            let concl = {
                let a = cp.arena_mut();
                let x0 = a.mk_fvar(0, b8);
                let x1 = a.mk_fvar(1, b64);
                let x2 = a.mk_fvar(2, b64);
                let x3 = a.mk_fvar(3, b32);
                let x4 = a.mk_fvar(4, bytes);
                let c_mk = a.mk_const(C_MK_EFF_REQ, Vec::new());
                let mk = mk_app_many(a, c_mk, &[x0, x1, x2, x3, x4]);
                let c_tg = a.mk_const(C_EFF_REQ_TAG, Vec::new());
                let lhs = a.mk_app(c_tg, mk);
                a.mk_eq_typed(b8, lhs, x0)
            };
            cp.use_lemma(
                eff_req_rec.proj_mk[0],
                concl,
                vec![],
                vec![(0, b8, tag_s), (1, b64, k_l), (2, b64, a1), (3, b32, a2), (4, bytes, pl)],
            )?
        };
        let tag_eq = cp.trans(tag_eq1, tag_eq2)?;

        let c_arg0 = cp.arena_mut().mk_const(C_EFF_REQ_ARG0, Vec::new());
        let arg0_eq1 = cp.app_eq(c_arg0, req_eq_mk)?;
        let arg0_eq2 = {
            let concl = {
                let a = cp.arena_mut();
                let x0 = a.mk_fvar(0, b8);
                let x1 = a.mk_fvar(1, b64);
                let x2 = a.mk_fvar(2, b64);
                let x3 = a.mk_fvar(3, b32);
                let x4 = a.mk_fvar(4, bytes);
                let c_mk = a.mk_const(C_MK_EFF_REQ, Vec::new());
                let mk = mk_app_many(a, c_mk, &[x0, x1, x2, x3, x4]);
                let c_a0 = a.mk_const(C_EFF_REQ_ARG0, Vec::new());
                let lhs = a.mk_app(c_a0, mk);
                a.mk_eq_typed(b64, lhs, x1)
            };
            cp.use_lemma(
                eff_req_rec.proj_mk[1],
                concl,
                vec![],
                vec![(0, b8, tag_s), (1, b64, k_l), (2, b64, a1), (3, b32, a2), (4, bytes, pl)],
            )?
        };
        let arg0_eq = cp.trans(arg0_eq1, arg0_eq2)?;
        let both = cp.conj(l, tag_eq, arg0_eq)?;

        let h_al = cp.assume(allow_tm);
        let h_u = cp.eq_mp(u_ma, h_al)?;
        let h_nl = cp.conj_r(l, h_u)?;
        let f_step = cp.not_elim(l, h_nl, both)?;
        cp.not_intro(l, allow_tm, f_step)
    })?;

    Ok((
        closed_effects_compose,
        mine_blocks_fs_write,
        mine_blocks_proc_spawn_launcher,
    ))
}

fn admit_fail_closed_theorem(
    core: &mut Core,
    pc: &ProofCombinatorHashes,
    fail_closed_external_unfold: Hash,
    itree_exec_suc: Hash,
    step_res_case_req: Hash,
) -> Result<Hash, CombError> {
    let l: &LogicHashes = &pc.na.nl.logic;

    // fail_closed_preserves_committed_state: FailClosedExternal sig H M
    admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s, q, p, r, w, b, nat, opt_p, ev_ty, tr_ty, fe, sig, h, m, fuel, st, prep, wv, tr, s_out, w_out, sn, req, hyps_tm, concl_tm) = {
            let a = cp.arena_mut();
            let s = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let r = a.ty_var(3);
            let w = a.ty_var(4);
            let b = a.ty_bool();
            let b8 = ty_bv8(a);
            let nat = ty_nat(a);
            let opt_p = ty_option(a, p);
            let ev_ty = ty_trace_event(a, q, p, r);
            let tr_ty = ty_list(a, ev_ty);
            let sr_ty = ty_step_res(a, s, q, r);
            let fe = ty_fail_event(a);
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let m_ty = ty_itree(a, s, q, p, r);
            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let m = a.mk_fvar(2, m_ty);
            let fuel = a.mk_fvar(10, nat);
            let st = a.mk_fvar(11, s);
            let prep = a.mk_fvar(12, opt_p);
            let wv = a.mk_fvar(13, w);
            let tr = a.mk_fvar(14, tr_ty);
            let s_out = a.mk_fvar(15, s);
            let w_out = a.mk_fvar(16, w);
            let sn = a.mk_fvar(17, s);
            let req = a.mk_fvar(18, q);
            let sfuel = mk_nat_suc(a, fuel);
            let c_ex = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w]);
            let exec = mk_app_many(a, c_ex, &[sig, h, m, sfuel, st, prep, wv, tr, s_out, w_out]);
            let c_ms = a.mk_const(C_ITREE_STEP, vec![s, q, p, r]);
            let ms = a.mk_app(c_ms, m);
            let st_sr = mk_app2(a, ms, st, prep);
            let c_sr = a.mk_const(C_STEP_REQ, vec![s, q, r]);
            let req_sr = mk_app2(a, c_sr, sn, req);
            let step_eq = a.mk_eq_typed(sr_ty, st_sr, req_sr);
            let c_vr = a.mk_const(C_SIG_VALID_REPLY, vec![q, p]);
            let sig_vrep = a.mk_app(c_vr, sig);
            let c_tg = a.mk_const(C_SIG_TAG_OF, vec![q, p]);
            let sig_tag = a.mk_app(c_tg, sig);
            let c_hc = a.mk_const(C_HANDLER_CRASH, vec![w, q, p]);
            let h_crash = a.mk_app(c_hc, h);
            let rep_v = a.mk_fvar(19, p);
            let vr_a = mk_app2(a, sig_vrep, req, rep_v);
            let nvr = mk_c_not(a, vr_a);
            let all_bad = mk_c_forall(a, 19, p, nvr);
            let wc = a.mk_fvar(20, w);
            let none_p = mk_none(a, p);
            let eq_p = a.mk_eq_typed(opt_p, prep, none_p);
            let hc_a = mk_app2(a, h_crash, wv, wc);
            let ex_wc = mk_c_exists(a, 20, w, hc_a);
            let cr_and = mk_c_and(a, eq_p, ex_wc);
            let no_crash = mk_c_not(a, cr_and);
            let h1 = mk_c_and(a, all_bad, no_crash);
            let h2 = mk_c_and(a, step_eq, h1);
            let hyps_tm = mk_c_and(a, exec, h2);

            let fev = a.mk_fvar(21, fe);
            let dom_tag = a.mk_const(C_FAIL_TRACE_DOMAIN_TAG, Vec::new());
            let c_efc = a.mk_const(C_EV_FAIL_CLOSED, vec![q, p, r]);
            let ev_fc = mk_app2(a, c_efc, fev, dom_tag);
            let nil_tr = mk_nil(a, ev_ty);
            let fc_tr = mk_cons(a, ev_ty, ev_fc, nil_tr);
            let eq_tr = a.mk_eq_typed(tr_ty, tr, fc_tr);
            let c_ft = a.mk_const(C_FAIL_REQ_TAG, Vec::new());
            let fev_tag = a.mk_app(c_ft, fev);
            let req_tag = a.mk_app(sig_tag, req);
            let eq_tg = a.mk_eq_typed(b8, fev_tag, req_tag);
            let fc_c = mk_c_and(a, eq_tr, eq_tg);
            let fc_ex = mk_c_exists(a, 21, fe, fc_c);
            let eq_s = a.mk_eq_typed(s, s_out, st);
            let eq_w = a.mk_eq_typed(w, w_out, wv);
            let eq_sw = mk_c_and(a, eq_s, eq_w);
            let concl_tm = mk_c_and(a, fc_ex, eq_sw);
            (s, q, p, r, w, b, nat, opt_p, ev_ty, tr_ty, fe, sig, h, m, fuel, st, prep, wv, tr, s_out, w_out, sn, req, hyps_tm, concl_tm)
        };

        let h_all = cp.assume(hyps_tm);
        let h_exec = cp.conj_l(l, h_all)?;
        let h_rest = cp.conj_r(l, h_all)?;
        let h_step_eq = cp.conj_l(l, h_rest)?;
        let h_rest2 = cp.conj_r(l, h_rest)?;
        let h_all_bad = cp.conj_l(l, h_rest2)?;
        let h_no_crash = cp.conj_r(l, h_rest2)?;

        let u_suc = use_itree_exec_suc(cp, itree_exec_suc, s, q, p, r, w, sig, h, m, fuel, st, prep, wv, tr, s_out, w_out)?;
        let dis = cp.eq_mp(u_suc, h_exec)?;
        let (step_d, cl_cr) = dest_or_term(cp.arena(), dis.concl)?;
        let (fr1, fq1, ft1, ff1) = extract_step_res_case_branches(cp.arena(), step_d)?;

        // Branch 1: step_d -> rewrite step M st prep = StepReq sn req
        let br_step = {
            let h_d = cp.assume(step_d);
            let ctx = {
                let a = cp.arena_mut();
                let t_sr = ty_step_res(a, s, q, r);
                let v = a.mk_fvar(95, t_sr);
                let cc = a.mk_const(C_STEP_RES_CASE, vec![s, q, r, b]);
                let app = mk_app_many(a, cc, &[v, fr1, fq1, ft1, ff1]);
                mk_lam(a, 95, t_sr, app)
            };
            let rw = cp.rewrite_ctx(ctx, h_step_eq)?;
            let red = use_step_res_case_req(cp, step_res_case_req, s, q, r, b, sn, req, fr1, fq1, ft1, ff1)?;
            let bt = cp.beta_reduce_n(fq1, &[sn, req])?;
            let tc = cp.trans_chain(&[rw, red, bt])?;
            let h_body = cp.eq_mp(tc, h_d)?;
            let h_ex_rep = cp.conj_r(l, h_body)?;

            let rep_v = cp.arena_mut().mk_fvar(65, p);
            let wn_v = cp.arena_mut().mk_fvar(66, w);
            let fev_v = cp.arena_mut().mk_fvar(68, fe);
            let (ok_br_tm, fc_br_tm, fe_conj_tm, inner_wn_tm, ex_wn_tm) = {
                let a = cp.arena_mut();
                let b8 = ty_bv8(a);
                let c_hs = a.mk_const(C_HANDLER_STEP, vec![w, q, p]);
                let h_step = a.mk_app(c_hs, h);
                let c_vr = a.mk_const(C_SIG_VALID_REPLY, vec![q, p]);
                let sig_vrep = a.mk_app(c_vr, sig);
                let c_tg = a.mk_const(C_SIG_TAG_OF, vec![q, p]);
                let sig_tag = a.mk_app(c_tg, sig);
                let hstep_tm = mk_app_many(a, h_step, &[wv, req, rep_v, wn_v]);
                let vrep_tm = mk_app2(a, sig_vrep, req, rep_v);
                let tt = a.mk_fvar(45, tr_ty);
                let c_eio = a.mk_const(C_EV_IO, vec![q, p, r]);
                let ev_io = mk_app2(a, c_eio, req, rep_v);
                let sr_p = mk_some(a, p, rep_v);
                let c_ex = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w]);
                let ex_rec = mk_app_many(a, c_ex, &[sig, h, m, fuel, sn, sr_p, wn_v, tt, s_out, w_out]);
                let io_tr = mk_cons(a, ev_ty, ev_io, tt);
                let eq_io = a.mk_eq_typed(tr_ty, tr, io_tr);
                let io_and = mk_c_and(a, eq_io, ex_rec);
                let ok_ex = mk_c_exists(a, 45, tr_ty, io_and);
                let ok_br_tm = mk_c_and(a, vrep_tm, ok_ex);

                let dom_tag = a.mk_const(C_FAIL_TRACE_DOMAIN_TAG, Vec::new());
                let c_efc = a.mk_const(C_EV_FAIL_CLOSED, vec![q, p, r]);
                let ev_fc = mk_app2(a, c_efc, fev_v, dom_tag);
                let c_ft = a.mk_const(C_FAIL_REQ_TAG, Vec::new());
                let fev_tag = a.mk_app(c_ft, fev_v);
                let req_tag = a.mk_app(sig_tag, req);
                let nil_tr = mk_nil(a, ev_ty);
                let fc_tr = mk_cons(a, ev_ty, ev_fc, nil_tr);
                let eq_tr = a.mk_eq_typed(tr_ty, tr, fc_tr);
                let eq_tg = a.mk_eq_typed(b8, fev_tag, req_tag);
                let eq_s = a.mk_eq_typed(s, s_out, st);
                let eq_w = a.mk_eq_typed(w, w_out, wv);
                let eq_sw = mk_c_and(a, eq_s, eq_w);
                let tg_sw = mk_c_and(a, eq_tg, eq_sw);
                let fe_conj_tm = mk_c_and(a, eq_tr, tg_sw);
                let fc_ex = mk_c_exists(a, 68, fe, fe_conj_tm);
                let nvr = mk_c_not(a, vrep_tm);
                let fc_br_tm = mk_c_and(a, nvr, fc_ex);
                let or_br = mk_c_or(a, ok_br_tm, fc_br_tm);
                let inner_wn_tm = mk_c_and(a, hstep_tm, or_br);
                let ex_wn_tm = mk_c_exists(a, 66, w, inner_wn_tm);
                (ok_br_tm, fc_br_tm, fe_conj_tm, inner_wn_tm, ex_wn_tm)
            };
            let h_ex_wn = cp.assume(ex_wn_tm);
            let h_wn = cp.assume(inner_wn_tm);
            let h_or = cp.conj_r(l, h_wn)?;

            // ok_br contradicts h_all_bad!
            let br_ok = {
                let h_ok = cp.assume(ok_br_tm);
                let h_vrep = cp.conj_l(l, h_ok)?;
                let h_not_vrep = cp.forall_elim(l, h_all_bad, rep_v)?;
                let f_step = cp.not_elim(l, h_not_vrep, h_vrep)?;
                cp.false_elim(l, f_step, concl_tm)?
            };
            // fc_br directly yields concl_tm!
            let br_fc = {
                let h_fc = cp.assume(fc_br_tm);
                let h_ex_fe = cp.conj_r(l, h_fc)?;
                let h_fe = cp.assume(fe_conj_tm);
                let eq_tr = cp.conj_l(l, h_fe)?;
                let rest = cp.conj_r(l, h_fe)?;
                let eq_tg = cp.conj_l(l, rest)?;
                let eq_sw = cp.conj_r(l, rest)?;
                let pred_fe = {
                    let a = cp.arena_mut();
                    let b8 = ty_bv8(a);
                    let fev = a.mk_fvar(21, fe);
                    let dom_tag = a.mk_const(C_FAIL_TRACE_DOMAIN_TAG, Vec::new());
                    let c_efc = a.mk_const(C_EV_FAIL_CLOSED, vec![q, p, r]);
                    let ev_fc = mk_app2(a, c_efc, fev, dom_tag);
                    let nil_tr = mk_nil(a, ev_ty);
                    let fc_tr = mk_cons(a, ev_ty, ev_fc, nil_tr);
                    let eq1 = a.mk_eq_typed(tr_ty, tr, fc_tr);
                    let c_ft = a.mk_const(C_FAIL_REQ_TAG, Vec::new());
                    let fev_tag = a.mk_app(c_ft, fev);
                    let c_tg = a.mk_const(C_SIG_TAG_OF, vec![q, p]);
                    let sig_tag = a.mk_app(c_tg, sig);
                    let req_tag = a.mk_app(sig_tag, req);
                    let eq2 = a.mk_eq_typed(b8, fev_tag, req_tag);
                    let cnd = mk_c_and(a, eq1, eq2);
                    mk_lam(a, 21, fe, cnd)
                };
                let cj_fe = cp.conj(l, eq_tr, eq_tg)?;
                let ex_fe = cp.exists_intro(l, fe, pred_fe, fev_v, cj_fe)?;
                let g = cp.conj(l, ex_fe, eq_sw)?;
                cp.exists_elim(l, h_ex_fe, 68, fe, g)?
            };

            let g_or = or_elim_disch(cp, l, h_or, ok_br_tm, br_ok, fc_br_tm, br_fc)?;
            let g_wn = cp.exists_elim(l, h_ex_wn, 66, w, g_or)?;
            cp.exists_elim(l, h_ex_rep, 65, p, g_wn)?
        };

        // Branch 2: cl_cr contradicts h_no_crash!
        let br_crash = {
            let h_cr = cp.assume(cl_cr);
            let h_p_none = cp.conj_l(l, h_cr)?;
            let h_ex_wc = cp.conj_r(l, h_cr)?;
            let wc_v = cp.arena_mut().mk_fvar(70, w);
            let trc_v = cp.arena_mut().mk_fvar(71, tr_ty);
            let (trc_conj_tm, ex_trc_tm) = {
                let a = cp.arena_mut();
                let c_mr = a.mk_const(C_ITREE_RECOVER, vec![s, q, p, r]);
                let mr = a.mk_app(c_mr, m);
                let rec_st = a.mk_app(mr, st);
                let none_p = mk_none(a, p);
                let c_hc = a.mk_const(C_HANDLER_CRASH, vec![w, q, p]);
                let h_crash = a.mk_app(c_hc, h);
                let ev_cr = a.mk_const(C_EV_CRASH, vec![q, p, r]);
                let c_ex = a.mk_const(C_ITREE_EXEC, vec![s, q, p, r, w]);
                let ex_c = mk_app_many(a, c_ex, &[sig, h, m, fuel, rec_st, none_p, wc_v, trc_v, s_out, w_out]);
                let cr_tr = mk_cons(a, ev_ty, ev_cr, trc_v);
                let eq_cr = a.mk_eq_typed(tr_ty, tr, cr_tr);
                let cr_in = mk_c_and(a, eq_cr, ex_c);
                let hc_a = mk_app2(a, h_crash, wv, wc_v);
                let trc_conj_tm = mk_c_and(a, hc_a, cr_in);
                let ex_trc_tm = mk_c_exists(a, 71, tr_ty, trc_conj_tm);
                (trc_conj_tm, ex_trc_tm)
            };
            let h_ex_trc = cp.assume(ex_trc_tm);
            let h_trc = cp.assume(trc_conj_tm);
            let h_hc = cp.conj_l(l, h_trc)?;
            let pred_wc = {
                let a = cp.arena_mut();
                let wc = a.mk_fvar(20, w);
                let c_hc = a.mk_const(C_HANDLER_CRASH, vec![w, q, p]);
                let h_crash = a.mk_app(c_hc, h);
                let hc_a = mk_app2(a, h_crash, wv, wc);
                mk_lam(a, 20, w, hc_a)
            };
            let ex_wc = cp.exists_intro(l, w, pred_wc, wc_v, h_hc)?;
            let can_cr = cp.conj(l, h_p_none, ex_wc)?;
            let f_step = cp.not_elim(l, h_no_crash, can_cr)?;
            let g0 = cp.false_elim(l, f_step, concl_tm)?;
            let g1 = cp.exists_elim(l, h_ex_trc, 71, tr_ty, g0)?;
            cp.exists_elim(l, h_ex_wc, 70, w, g1)?
        };

        let g_concl = or_elim_disch(cp, l, dis, step_d, br_step, cl_cr, br_crash)?;
        let imp = cp.disch(l, hyps_tm, g_concl)?;
        let fa = cp.forall_intro_many(
            l,
            &[
                (10, nat),
                (11, s),
                (12, opt_p),
                (13, w),
                (14, tr_ty),
                (15, s),
                (16, w),
                (17, s),
                (18, q),
            ],
            imp,
        )?;
        let u_fc = {
            let concl = {
                let a = cp.arena_mut();
                let c_fc = a.mk_const(C_FAIL_CLOSED_EXTERNAL, vec![s, q, p, r, w]);
                let lhs = mk_app3(a, c_fc, sig, h, m);
                let mut rhs = mk_c_imp(a, hyps_tm, concl_tm);
                for &(vid, vty) in [
                    (18, q),
                    (17, s),
                    (16, w),
                    (15, s),
                    (14, tr_ty),
                    (13, w),
                    (12, opt_p),
                    (11, s),
                    (10, nat),
                ]
                .iter()
                {
                    rhs = mk_c_forall(a, vid, vty, rhs);
                }
                a.mk_eq_typed(b, lhs, rhs)
            };
            cp.use_lemma(fail_closed_external_unfold, concl, vec![], vec![])?
        };
        cp.eq_mp_rev(u_fc, fa)
    })
}


// ============================================================================
// Step 2b: Monad Laws (`itree_bind_ret_right`, `itree_bind_ret_left`, `itree_bind_assoc`)
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn use_itree_init_mk(
    cp: &mut CombProof<'_>,
    itree_init_mk: Hash,
    s: TypeId,
    q: TypeId,
    p: TypeId,
    r: TypeId,
    init_v: TermId,
    rec_v: TermId,
    step_v: TermId,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let v0 = a.ty_var(0);
        let v1 = a.ty_var(1);
        let v2 = a.ty_var(2);
        let v3 = a.ty_var(3);
        let o_p = ty_option(a, v2);
        let r_ty = a.ty_fun(v0, v0);
        let sr = ty_step_res(a, v0, v1, v3);
        let s_ty = ty_fun_many(a, &[v0, o_p], sr);
        let x0 = a.mk_fvar(0, v0);
        let x1 = a.mk_fvar(1, r_ty);
        let x2 = a.mk_fvar(2, s_ty);
        let c_mk = a.mk_const(C_MK_ITREE, vec![v0, v1, v2, v3]);
        let mk = mk_app3(a, c_mk, x0, x1, x2);
        let c_in = a.mk_const(C_ITREE_INIT, vec![v0, v1, v2, v3]);
        let lhs = a.mk_app(c_in, mk);
        a.mk_eq_typed(v0, lhs, x0)
    };
    let opt_p = ty_option(cp.arena_mut(), p);
    let r_ty = cp.arena_mut().ty_fun(s, s);
    let sr = ty_step_res(cp.arena_mut(), s, q, r);
    let s_ty = ty_fun_many(cp.arena_mut(), &[s, opt_p], sr);
    cp.use_lemma(
        itree_init_mk,
        concl,
        vec![(0, s), (1, q), (2, p), (3, r)],
        vec![(0, s, init_v), (1, r_ty, rec_v), (2, s_ty, step_v)],
    )
}

#[allow(clippy::too_many_arguments)]
fn use_itree_recover_mk(
    cp: &mut CombProof<'_>,
    itree_recover_mk: Hash,
    s: TypeId,
    q: TypeId,
    p: TypeId,
    r: TypeId,
    init_v: TermId,
    rec_v: TermId,
    step_v: TermId,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let v0 = a.ty_var(0);
        let v1 = a.ty_var(1);
        let v2 = a.ty_var(2);
        let v3 = a.ty_var(3);
        let o_p = ty_option(a, v2);
        let r_ty = a.ty_fun(v0, v0);
        let sr = ty_step_res(a, v0, v1, v3);
        let s_ty = ty_fun_many(a, &[v0, o_p], sr);
        let x0 = a.mk_fvar(0, v0);
        let x1 = a.mk_fvar(1, r_ty);
        let x2 = a.mk_fvar(2, s_ty);
        let c_mk = a.mk_const(C_MK_ITREE, vec![v0, v1, v2, v3]);
        let mk = mk_app3(a, c_mk, x0, x1, x2);
        let c_rc = a.mk_const(C_ITREE_RECOVER, vec![v0, v1, v2, v3]);
        let lhs = a.mk_app(c_rc, mk);
        a.mk_eq_typed(r_ty, lhs, x1)
    };
    let opt_p = ty_option(cp.arena_mut(), p);
    let r_ty = cp.arena_mut().ty_fun(s, s);
    let sr = ty_step_res(cp.arena_mut(), s, q, r);
    let s_ty = ty_fun_many(cp.arena_mut(), &[s, opt_p], sr);
    cp.use_lemma(
        itree_recover_mk,
        concl,
        vec![(0, s), (1, q), (2, p), (3, r)],
        vec![(0, s, init_v), (1, r_ty, rec_v), (2, s_ty, step_v)],
    )
}

#[allow(clippy::too_many_arguments)]
fn use_itree_step_mk(
    cp: &mut CombProof<'_>,
    itree_step_mk: Hash,
    s: TypeId,
    q: TypeId,
    p: TypeId,
    r: TypeId,
    init_v: TermId,
    rec_v: TermId,
    step_v: TermId,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let v0 = a.ty_var(0);
        let v1 = a.ty_var(1);
        let v2 = a.ty_var(2);
        let v3 = a.ty_var(3);
        let o_p = ty_option(a, v2);
        let r_ty = a.ty_fun(v0, v0);
        let sr = ty_step_res(a, v0, v1, v3);
        let s_ty = ty_fun_many(a, &[v0, o_p], sr);
        let x0 = a.mk_fvar(0, v0);
        let x1 = a.mk_fvar(1, r_ty);
        let x2 = a.mk_fvar(2, s_ty);
        let c_mk = a.mk_const(C_MK_ITREE, vec![v0, v1, v2, v3]);
        let mk = mk_app3(a, c_mk, x0, x1, x2);
        let c_st = a.mk_const(C_ITREE_STEP, vec![v0, v1, v2, v3]);
        let lhs = a.mk_app(c_st, mk);
        a.mk_eq_typed(s_ty, lhs, x2)
    };
    let opt_p = ty_option(cp.arena_mut(), p);
    let r_ty = cp.arena_mut().ty_fun(s, s);
    let sr = ty_step_res(cp.arena_mut(), s, q, r);
    let s_ty = ty_fun_many(cp.arena_mut(), &[s, opt_p], sr);
    cp.use_lemma(
        itree_step_mk,
        concl,
        vec![(0, s), (1, q), (2, p), (3, r)],
        vec![(0, s, init_v), (1, r_ty, rec_v), (2, s_ty, step_v)],
    )
}

#[allow(clippy::too_many_arguments)]
fn use_itree_bind_unfold(
    cp: &mut CombProof<'_>,
    itree_bind_unfold: Hash,
    s1: TypeId,
    s2: TypeId,
    q: TypeId,
    p: TypeId,
    ta: TypeId,
    tb: TypeId,
    m: TermId,
    k: TermId,
) -> Result<(Step, TermId, TermId, TermId), CombError> {
    let concl = {
        let a = cp.arena_mut();
        let v0 = a.ty_var(0);
        let v1 = a.ty_var(1);
        let v2 = a.ty_var(2);
        let v3 = a.ty_var(3);
        let v4 = a.ty_var(4);
        let v5 = a.ty_var(5);
        let o_p = ty_option(a, v3);
        let m1_ty = ty_itree(a, v0, v2, v3, v4);
        let m2_ty = ty_itree(a, v1, v2, v3, v5);
        let k_ty = a.ty_fun(v4, m2_ty);
        let as2 = ty_pair(a, v4, v1);
        let st_v = ty_sum(a, v0, as2);
        let sb = ty_step_res(a, st_v, v2, v5);
        let res_ty = ty_itree(a, st_v, v2, v3, v5);
        let x0 = a.mk_fvar(0, m1_ty);
        let x1 = a.mk_fvar(1, k_ty);
        let c_bind = a.mk_const(C_ITREE_BIND, vec![v0, v1, v2, v3, v4, v5]);
        let lhs = mk_app2(a, c_bind, x0, x1);
        let ci0 = a.mk_const(C_ITREE_INIT, vec![v0, v2, v3, v4]);
        let m_init = a.mk_app(ci0, x0);
        let cr0 = a.mk_const(C_ITREE_RECOVER, vec![v0, v2, v3, v4]);
        let m_rec = a.mk_app(cr0, x0);
        let cs0 = a.mk_const(C_ITREE_STEP, vec![v0, v2, v3, v4]);
        let m_step = a.mk_app(cs0, x0);
        let init_st = mk_inl(a, v0, as2, m_init);
        let z1 = a.mk_fvar(10, v0);
        let pr = a.mk_fvar(11, as2);
        let pr_a = mk_fst(a, v4, v1, pr);
        let pr_s2 = mk_snd(a, v4, v1, pr);
        let k_pra = a.mk_app(x1, pr_a);
        let cr1 = a.mk_const(C_ITREE_RECOVER, vec![v1, v2, v3, v5]);
        let ka_rec = a.mk_app(cr1, k_pra);
        let mz1 = a.mk_app(m_rec, z1);
        let inl_mz1 = mk_inl(a, v0, as2, mz1);
        let rec_inl = mk_lam(a, 10, v0, inl_mz1);
        let kr2 = a.mk_app(ka_rec, pr_s2);
        let pr_kr = mk_pair(a, v4, v1, pr_a, kr2);
        let inr_kr = mk_inr(a, v0, as2, pr_kr);
        let rec_inr = mk_lam(a, 11, as2, inr_kr);
        let sv_b = a.mk_fvar(12, st_v);
        let sc_rec = mk_sum_case(a, v0, as2, st_v, sv_b, rec_inl, rec_inr);
        let rec_fn = mk_lam(a, 12, st_v, sc_rec);
        let prp = a.mk_fvar(13, o_p);
        let av = a.mk_fvar(14, v4);
        let x2v = a.mk_fvar(15, v1);
        let pr_ax = mk_pair(a, v4, v1, av, x2v);
        let inr_ax = mk_inr(a, v0, as2, pr_ax);
        let lift_a = mk_lam(a, 15, v1, inr_ax);
        let ka = a.mk_app(x1, av);
        let ci1 = a.mk_const(C_ITREE_INIT, vec![v1, v2, v3, v5]);
        let ka_in = a.mk_app(ci1, ka);
        let cs1 = a.mk_const(C_ITREE_STEP, vec![v1, v2, v3, v5]);
        let ka_st = a.mk_app(cs1, ka);
        let ka_first = mk_app2(a, ka_st, ka_in, prp);
        let c_map = a.mk_const(C_STEP_RES_MAP_STATE, vec![v1, v2, v5, st_v]);
        let map_ka = mk_app2(a, c_map, lift_a, ka_first);
        let on_m_ret = mk_lam(a, 14, v4, map_ka);
        let x1n = a.mk_fvar(16, v0);
        let qv = a.mk_fvar(17, v2);
        let inl_x1n = mk_inl(a, v0, as2, x1n);
        let c_rqb = a.mk_const(C_STEP_REQ, vec![st_v, v2, v5]);
        let rqb = mk_app2(a, c_rqb, inl_x1n, qv);
        let on_m_req = mk_lam_many(a, &[(16, v0), (17, v2)], rqb);
        let c_tb = a.mk_const(C_STEP_TAU, vec![st_v, v2, v5]);
        let tb_a = a.mk_app(c_tb, inl_x1n);
        let on_m_tau = mk_lam(a, 16, v0, tb_a);
        let on_m_flt = a.mk_const(C_STEP_FAULT, vec![st_v, v2, v5]);
        let ms_z1 = mk_app2(a, m_step, z1, prp);
        let c_sc = a.mk_const(C_STEP_RES_CASE, vec![v0, v2, v4, sb]);
        let inl_b = mk_app_many(a, c_sc, &[ms_z1, on_m_ret, on_m_req, on_m_tau, on_m_flt]);
        let step_inl = mk_lam(a, 10, v0, inl_b);
        let pr_px = mk_pair(a, v4, v1, pr_a, x2v);
        let inr_px = mk_inr(a, v0, as2, pr_px);
        let lift_pr = mk_lam(a, 15, v1, inr_px);
        let kpra_st = a.mk_app(cs1, k_pra);
        let kpra_sr = mk_app2(a, kpra_st, pr_s2, prp);
        let inr_b = mk_app2(a, c_map, lift_pr, kpra_sr);
        let step_inr = mk_lam(a, 11, as2, inr_b);
        let sc_st = mk_sum_case(a, v0, as2, sb, sv_b, step_inl, step_inr);
        let step_fn = mk_lam_many(a, &[(12, st_v), (13, o_p)], sc_st);
        let c_mk = a.mk_const(C_MK_ITREE, vec![st_v, v2, v3, v5]);
        let rhs = mk_app3(a, c_mk, init_st, rec_fn, step_fn);
        a.mk_eq_typed(res_ty, lhs, rhs)
    };
    let m1_ty = ty_itree(cp.arena_mut(), s1, q, p, ta);
    let m2_ty = ty_itree(cp.arena_mut(), s2, q, p, tb);
    let k_ty = cp.arena_mut().ty_fun(ta, m2_ty);
    let u = cp.use_lemma(
        itree_bind_unfold,
        concl,
        vec![(0, s1), (1, s2), (2, q), (3, p), (4, ta), (5, tb)],
        vec![(0, m1_ty, m), (1, k_ty, k)],
    )?;
    let rhs_mk = match cp.arena().terms.get(u.concl)?.clone() {
        holw_core::hol::TermKind::App(_, rhs) => rhs,
        _ => return Err(CombError::Rule("expected eq in u_bind")),
    };
    let mut cur = rhs_mk;
    let mut mk_args = Vec::with_capacity(3);
    for _ in 0..3 {
        match cp.arena().terms.get(cur)?.clone() {
            holw_core::hol::TermKind::App(f, arg) => {
                mk_args.push(arg);
                cur = f;
            }
            _ => return Err(CombError::Rule("expected 3-arg MkITree")),
        }
    }
    Ok((u, mk_args[2], mk_args[1], mk_args[0]))
}

#[allow(clippy::too_many_arguments)]
fn use_itree_ret_unfold(
    cp: &mut CombProof<'_>,
    itree_ret_unfold: Hash,
    q: TypeId,
    p: TypeId,
    r: TypeId,
    rv: TermId,
) -> Result<(Step, TermId, TermId, TermId), CombError> {
    let concl = {
        let a = cp.arena_mut();
        let v0 = a.ty_var(0);
        let v1 = a.ty_var(1);
        let v2 = a.ty_var(2);
        let u = ty_unit(a);
        let o_p = ty_option(a, v1);
        let res_ty = ty_itree(a, u, v0, v1, v2);
        let x = a.mk_fvar(0, v2);
        let c_r = a.mk_const(C_ITREE_RET, vec![v0, v1, v2]);
        let lhs = a.mk_app(c_r, x);
        let uv = mk_unit_val(a);
        let u10 = a.mk_fvar(10, u);
        let rec_fn = mk_lam(a, 10, u, u10);
        let c_sr = a.mk_const(C_STEP_RET, vec![u, v0, v2]);
        let sr = a.mk_app(c_sr, x);
        let step_fn = mk_lam_many(a, &[(10, u), (11, o_p)], sr);
        let c_mk = a.mk_const(C_MK_ITREE, vec![u, v0, v1, v2]);
        let rhs = mk_app3(a, c_mk, uv, rec_fn, step_fn);
        a.mk_eq_typed(res_ty, lhs, rhs)
    };
    let u = cp.use_lemma(
        itree_ret_unfold,
        concl,
        vec![(0, q), (1, p), (2, r)],
        vec![(0, r, rv)],
    )?;
    let rhs_mk = match cp.arena().terms.get(u.concl)?.clone() {
        holw_core::hol::TermKind::App(_, rhs) => rhs,
        _ => return Err(CombError::Rule("expected eq in u_ret")),
    };
    let mut cur = rhs_mk;
    let mut mk_args = Vec::with_capacity(3);
    for _ in 0..3 {
        match cp.arena().terms.get(cur)?.clone() {
            holw_core::hol::TermKind::App(f, arg) => {
                mk_args.push(arg);
                cur = f;
            }
            _ => return Err(CombError::Rule("expected 3-arg MkITree")),
        }
    }
    Ok((u, mk_args[2], mk_args[1], mk_args[0]))
}

#[allow(clippy::too_many_arguments)]
fn use_sim_implies_refines(
    cp: &mut CombProof<'_>,
    l: &LogicHashes,
    itree_sim_implies_trace_refines: Hash,
    s1: TypeId,
    s2: TypeId,
    q: TypeId,
    p: TypeId,
    r: TypeId,
    w: TypeId,
    sig: TermId,
    h: TermId,
    rs: TermId,
    m1: TermId,
    m2: TermId,
    wv: TermId,
    h_sim: Step,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let v0 = a.ty_var(0);
        let v1 = a.ty_var(1);
        let v2 = a.ty_var(2);
        let v3 = a.ty_var(3);
        let v4 = a.ty_var(4);
        let v5 = a.ty_var(5);
        let b = a.ty_bool();
        let sig_ty = ty_eff_sig(a, v2, v3);
        let h_ty = ty_handler(a, v5, v2, v3);
        let rs_ty = ty_fun_many(a, &[v0, v1], b);
        let m1_ty = ty_itree(a, v0, v2, v3, v4);
        let m2_ty = ty_itree(a, v1, v2, v3, v4);
        let x0 = a.mk_fvar(0, sig_ty);
        let x1 = a.mk_fvar(1, h_ty);
        let x2 = a.mk_fvar(2, rs_ty);
        let x3 = a.mk_fvar(3, m1_ty);
        let x4 = a.mk_fvar(4, m2_ty);
        let x5 = a.mk_fvar(5, v5);
        let c_fs = a.mk_const(C_ITREE_FWD_SIM, vec![v0, v1, v2, v3, v4]);
        let lhs = mk_app3(a, c_fs, x2, x3, x4);
        let c_rf = a.mk_const(C_ITREE_REFINES, vec![v0, v1, v2, v3, v4, v5]);
        let rhs = mk_app_many(a, c_rf, &[x0, x1, x3, x4, x5]);
        mk_c_imp(a, lhs, rhs)
    };
    let b = cp.arena().ty_bool();
    let sig_ty = ty_eff_sig(cp.arena_mut(), q, p);
    let h_ty = ty_handler(cp.arena_mut(), w, q, p);
    let rs_ty = ty_fun_many(cp.arena_mut(), &[s1, s2], b);
    let m1_ty = ty_itree(cp.arena_mut(), s1, q, p, r);
    let m2_ty = ty_itree(cp.arena_mut(), s2, q, p, r);
    let lem = cp.use_lemma(
        itree_sim_implies_trace_refines,
        concl,
        vec![(0, s1), (1, s2), (2, q), (3, p), (4, r), (5, w)],
        vec![
            (0, sig_ty, sig),
            (1, h_ty, h),
            (2, rs_ty, rs),
            (3, m1_ty, m1),
            (4, m2_ty, m2),
            (5, w, wv),
        ],
    )?;
    cp.mp(l, lem, h_sim)
}

#[allow(clippy::too_many_arguments)]
fn use_refines_antisym_equiv(
    cp: &mut CombProof<'_>,
    l: &LogicHashes,
    itree_refines_antisym_equiv: Hash,
    s1: TypeId,
    s2: TypeId,
    q: TypeId,
    p: TypeId,
    r: TypeId,
    w: TypeId,
    sig: TermId,
    h: TermId,
    m1: TermId,
    m2: TermId,
    wv: TermId,
    h_ref12: Step,
    h_ref21: Step,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let v0 = a.ty_var(0);
        let v1 = a.ty_var(1);
        let v2 = a.ty_var(2);
        let v3 = a.ty_var(3);
        let v4 = a.ty_var(4);
        let v5 = a.ty_var(5);
        let sig_ty = ty_eff_sig(a, v2, v3);
        let h_ty = ty_handler(a, v5, v2, v3);
        let m1_ty = ty_itree(a, v0, v2, v3, v4);
        let m2_ty = ty_itree(a, v1, v2, v3, v4);
        let x0 = a.mk_fvar(0, sig_ty);
        let x1 = a.mk_fvar(1, h_ty);
        let x2 = a.mk_fvar(2, m1_ty);
        let x3 = a.mk_fvar(3, m2_ty);
        let x4 = a.mk_fvar(4, v5);
        let c12 = a.mk_const(C_ITREE_REFINES, vec![v0, v1, v2, v3, v4, v5]);
        let r12 = mk_app_many(a, c12, &[x0, x1, x2, x3, x4]);
        let c21 = a.mk_const(C_ITREE_REFINES, vec![v1, v0, v2, v3, v4, v5]);
        let r21 = mk_app_many(a, c21, &[x0, x1, x3, x2, x4]);
        let ceq = a.mk_const(C_ITREE_TRACE_EQUIV, vec![v0, v1, v2, v3, v4, v5]);
        let eq = mk_app_many(a, ceq, &[x0, x1, x2, x3, x4]);
        let i2 = mk_c_imp(a, r21, eq);
        mk_c_imp(a, r12, i2)
    };
    let sig_ty = ty_eff_sig(cp.arena_mut(), q, p);
    let h_ty = ty_handler(cp.arena_mut(), w, q, p);
    let m1_ty = ty_itree(cp.arena_mut(), s1, q, p, r);
    let m2_ty = ty_itree(cp.arena_mut(), s2, q, p, r);
    let lem = cp.use_lemma(
        itree_refines_antisym_equiv,
        concl,
        vec![(0, s1), (1, s2), (2, q), (3, p), (4, r), (5, w)],
        vec![
            (0, sig_ty, sig),
            (1, h_ty, h),
            (2, m1_ty, m1),
            (3, m2_ty, m2),
            (4, w, wv),
        ],
    )?;
    let s1_m = cp.mp(l, lem, h_ref12)?;
    cp.mp(l, s1_m, h_ref21)
}

#[allow(clippy::too_many_arguments)]
fn use_step_res_cases_for(
    cp: &mut CombProof<'_>,
    step_res_cases: Hash,
    ts: TypeId,
    tq: TypeId,
    tr: TypeId,
    sr: TermId,
) -> Result<Step, CombError> {
    let concl = {
        let a = cp.arena_mut();
        let v0 = a.ty_var(0);
        let v1 = a.ty_var(1);
        let v2 = a.ty_var(2);
        let fe = ty_fail_event(a);
        let tres = ty_step_res(a, v0, v1, v2);
        let vsr = a.mk_fvar(0, tres);
        let rv = a.mk_fvar(10, v2);
        let sv = a.mk_fvar(11, v0);
        let qv = a.mk_fvar(12, v1);
        let ev = a.mk_fvar(13, fe);
        let c_ret = a.mk_const(C_STEP_RET, vec![v0, v1, v2]);
        let c_req = a.mk_const(C_STEP_REQ, vec![v0, v1, v2]);
        let c_tau = a.mk_const(C_STEP_TAU, vec![v0, v1, v2]);
        let c_flt = a.mk_const(C_STEP_FAULT, vec![v0, v1, v2]);
        let a_ret = a.mk_app(c_ret, rv);
        let a_req = mk_app2(a, c_req, sv, qv);
        let a_tau = a.mk_app(c_tau, sv);
        let a_flt = a.mk_app(c_flt, ev);
        let eq_ret = a.mk_eq_typed(tres, vsr, a_ret);
        let eq_req = a.mk_eq_typed(tres, vsr, a_req);
        let eq_tau = a.mk_eq_typed(tres, vsr, a_tau);
        let eq_flt = a.mk_eq_typed(tres, vsr, a_flt);
        let e_ret = mk_c_exists(a, 10, v2, eq_ret);
        let e_req_q = mk_c_exists(a, 12, v1, eq_req);
        let e_req = mk_c_exists(a, 11, v0, e_req_q);
        let e_tau = mk_c_exists(a, 11, v0, eq_tau);
        let e_flt = mk_c_exists(a, 13, fe, eq_flt);
        let o1 = mk_c_or(a, e_tau, e_flt);
        let o2 = mk_c_or(a, e_req, o1);
        mk_c_or(a, e_ret, o2)
    };
    let tres = ty_step_res(cp.arena_mut(), ts, tq, tr);
    cp.use_lemma(step_res_cases, concl, vec![(0, ts), (1, tq), (2, tr)], vec![(0, tres, sr)])
}

#[allow(clippy::too_many_arguments)]
fn use_step_res_map_state_lemma(
    cp: &mut CombProof<'_>,
    h_lem: Hash,
    kind: u8,
    ts1: TypeId,
    tq: TypeId,
    tr: TypeId,
    ts2: TypeId,
    f_tm: TermId,
    arg1: TermId,
    arg2: Option<TermId>,
) -> Result<Step, CombError> {
    let fe = ty_fail_event(cp.arena_mut());
    let concl = {
        let a = cp.arena_mut();
        let v0 = a.ty_var(0);
        let v1 = a.ty_var(1);
        let v2 = a.ty_var(2);
        let v3 = a.ty_var(3);
        let tres2 = ty_step_res(a, v3, v1, v2);
        let f_t = a.ty_fun(v0, v3);
        let vf = a.mk_fvar(0, f_t);
        let cm = a.mk_const(C_STEP_RES_MAP_STATE, vec![v0, v1, v2, v3]);
        match kind {
            0 => {
                let xr = a.mk_fvar(1, v2);
                let c1 = a.mk_const(C_STEP_RET, vec![v0, v1, v2]);
                let sr1 = a.mk_app(c1, xr);
                let lhs = mk_app2(a, cm, vf, sr1);
                let c2 = a.mk_const(C_STEP_RET, vec![v3, v1, v2]);
                let rhs = a.mk_app(c2, xr);
                a.mk_eq_typed(tres2, lhs, rhs)
            }
            1 => {
                let xs = a.mk_fvar(1, v0);
                let xq = a.mk_fvar(2, v1);
                let c1 = a.mk_const(C_STEP_REQ, vec![v0, v1, v2]);
                let sr1 = mk_app2(a, c1, xs, xq);
                let lhs = mk_app2(a, cm, vf, sr1);
                let fx = a.mk_app(vf, xs);
                let c2 = a.mk_const(C_STEP_REQ, vec![v3, v1, v2]);
                let rhs = mk_app2(a, c2, fx, xq);
                a.mk_eq_typed(tres2, lhs, rhs)
            }
            2 => {
                let xs = a.mk_fvar(1, v0);
                let c1 = a.mk_const(C_STEP_TAU, vec![v0, v1, v2]);
                let sr1 = a.mk_app(c1, xs);
                let lhs = mk_app2(a, cm, vf, sr1);
                let fx = a.mk_app(vf, xs);
                let c2 = a.mk_const(C_STEP_TAU, vec![v3, v1, v2]);
                let rhs = a.mk_app(c2, fx);
                a.mk_eq_typed(tres2, lhs, rhs)
            }
            _ => {
                let xev = a.mk_fvar(1, fe);
                let c1 = a.mk_const(C_STEP_FAULT, vec![v0, v1, v2]);
                let sr1 = a.mk_app(c1, xev);
                let lhs = mk_app2(a, cm, vf, sr1);
                let c2 = a.mk_const(C_STEP_FAULT, vec![v3, v1, v2]);
                let rhs = a.mk_app(c2, xev);
                a.mk_eq_typed(tres2, lhs, rhs)
            }
        }
    };
    let f_t = cp.arena_mut().ty_fun(ts1, ts2);
    let mut subst = vec![(0, f_t, f_tm)];
    match kind {
        0 => subst.push((1, tr, arg1)),
        1 => {
            subst.push((1, ts1, arg1));
            if let Some(a2) = arg2 {
                subst.push((2, tq, a2));
            }
        }
        2 => subst.push((1, ts1, arg1)),
        _ => subst.push((1, fe, arg1)),
    }
    cp.use_lemma(h_lem, concl, vec![(0, ts1), (1, tq), (2, tr), (3, ts2)], subst)
}

/// Build the `StepResCase` step-matching obligation for `ITreeFwdSim R M1 M2`
/// given `sr1` (of type `StepRes(sa, q, r)`), `sr2` (of type `StepRes(sb, q, r)`), and `rel_tm : sa -> sb -> bool`.
fn build_fwd_sim_step_branches(
    a: &mut HolArena,
    sa: TypeId,
    sb: TypeId,
    q: TypeId,
    r: TypeId,
    rel_tm: TermId,
    sr2: TermId,
) -> (TermId, TermId, TermId, TermId) {
    let fe = ty_fail_event(a);
    let sr2_ty = ty_step_res(a, sb, q, r);
    let rv = a.mk_fvar(20, r);
    let c_ret2 = a.mk_const(C_STEP_RET, vec![sb, q, r]);
    let ret2_rv = a.mk_app(c_ret2, rv);
    let eq_ret2 = a.mk_eq_typed(sr2_ty, sr2, ret2_rv);
    let on_ret = mk_lam(a, 20, r, eq_ret2);

    let z1n = a.mk_fvar(21, sa);
    let zq = a.mk_fvar(22, q);
    let z2n = a.mk_fvar(23, sb);
    let c_req2 = a.mk_const(C_STEP_REQ, vec![sb, q, r]);
    let req2_a = mk_app2(a, c_req2, z2n, zq);
    let eq_req2 = a.mk_eq_typed(sr2_ty, sr2, req2_a);
    let rs_n = mk_app2(a, rel_tm, z1n, z2n);
    let req_c = mk_c_and(a, eq_req2, rs_n);
    let req_ex = mk_c_exists(a, 23, sb, req_c);
    let on_req = mk_lam_many(a, &[(21, sa), (22, q)], req_ex);

    let c_tau2 = a.mk_const(C_STEP_TAU, vec![sb, q, r]);
    let tau2_a = a.mk_app(c_tau2, z2n);
    let eq_tau2 = a.mk_eq_typed(sr2_ty, sr2, tau2_a);
    let tau_c = mk_c_and(a, eq_tau2, rs_n);
    let tau_ex = mk_c_exists(a, 23, sb, tau_c);
    let on_tau = mk_lam(a, 21, sa, tau_ex);

    let zfe = a.mk_fvar(24, fe);
    let c_flt2 = a.mk_const(C_STEP_FAULT, vec![sb, q, r]);
    let flt2_a = a.mk_app(c_flt2, zfe);
    let eq_flt2 = a.mk_eq_typed(sr2_ty, sr2, flt2_a);
    let on_flt = mk_lam(a, 24, fe, eq_flt2);

    (on_ret, on_req, on_tau, on_flt)
}

/// Given `sr1 = StepResMapState f1 src` and `sr2 = StepResMapState f2 src` (with `src : StepRes(tsrc, q, r)`),
/// where `on_state(cp, z_src) -> Step` proves `rel_tm (f1 z_src) (f2 z_src)`,
/// prove the `StepResCase sr1 on_ret on_req on_tau on_flt` goal for `ITreeFwdSim rel_tm M1 M2`!
/// Pass `f1_opt = None` when `sr1 = src` directly (no map on side 1), and similarly for `f2_opt`.
#[allow(clippy::too_many_arguments)]
fn prove_mapped_step_match(
    cp: &mut CombProof<'_>,
    l: &LogicHashes,
    step_res_case_ret: Hash,
    step_res_case_req: Hash,
    step_res_case_tau: Hash,
    step_res_case_fault: Hash,
    step_res_cases: Hash,
    step_res_map_state_ret: Hash,
    step_res_map_state_req: Hash,
    step_res_map_state_tau: Hash,
    step_res_map_state_fault: Hash,
    tsrc: TypeId,
    sa: TypeId,
    sb: TypeId,
    q: TypeId,
    r: TypeId,
    rel_tm: TermId,
    src_sr: TermId,
    sr1: TermId,
    sr2: TermId,
    eq_sr1: Step, // sr1 = map f1 src_sr  (or sr1 = src_sr if f1_opt is None)
    eq_sr2: Step, // sr2 = map f2 src_sr  (or sr2 = src_sr if f2_opt is None)
    f1_opt: Option<TermId>,
    f2_opt: Option<TermId>,
    on_state: impl Fn(&mut CombProof<'_>, TermId) -> Result<Step, CombError>,
) -> Result<Step, CombError> {
    let b = cp.arena().ty_bool();
    let fe = ty_fail_event(cp.arena_mut());
    let (on_ret, on_req, on_tau, on_flt) =
        build_fwd_sim_step_branches(cp.arena_mut(), sa, sb, q, r, rel_tm, sr2);

    let sr_cases = use_step_res_cases_for(cp, step_res_cases, tsrc, q, r, src_sr)?;
    let t_src_sr = ty_step_res(cp.arena_mut(), tsrc, q, r);
    let (rv_c, sv_c, qv_c, ev_c) = {
        let a = cp.arena_mut();
        (a.mk_fvar(70, r), a.mk_fvar(71, tsrc), a.mk_fvar(72, q), a.mk_fvar(73, fe))
    };
    let (eq_ret, eq_req, eq_tau, eq_flt) = {
        let a = cp.arena_mut();
        let c_ret = a.mk_const(C_STEP_RET, vec![tsrc, q, r]);
        let c_req = a.mk_const(C_STEP_REQ, vec![tsrc, q, r]);
        let c_tau = a.mk_const(C_STEP_TAU, vec![tsrc, q, r]);
        let c_flt = a.mk_const(C_STEP_FAULT, vec![tsrc, q, r]);
        let a_ret = a.mk_app(c_ret, rv_c);
        let a_req = mk_app2(a, c_req, sv_c, qv_c);
        let a_tau = a.mk_app(c_tau, sv_c);
        let a_flt = a.mk_app(c_flt, ev_c);
        (
            a.mk_eq_typed(t_src_sr, src_sr, a_ret),
            a.mk_eq_typed(t_src_sr, src_sr, a_req),
            a.mk_eq_typed(t_src_sr, src_sr, a_tau),
            a.mk_eq_typed(t_src_sr, src_sr, a_flt),
        )
    };
    let ex_ret = mk_c_exists(cp.arena_mut(), 70, r, eq_ret);
    let ex_req_q = mk_c_exists(cp.arena_mut(), 72, q, eq_req);
    let ex_req = mk_c_exists(cp.arena_mut(), 71, tsrc, ex_req_q);
    let ex_tau = mk_c_exists(cp.arena_mut(), 71, tsrc, eq_tau);
    let ex_flt = mk_c_exists(cp.arena_mut(), 73, fe, eq_flt);
    let d_tf = mk_c_or(cp.arena_mut(), ex_tau, ex_flt);
    let d_rtf = mk_c_or(cp.arena_mut(), ex_req, d_tf);

    let lift_eq = |cp: &mut CombProof<'_>,
                   base_eq: Step,
                   f_opt: Option<TermId>,
                   s_dst: TypeId,
                   kind: u8,
                   h_map: Hash,
                   h_src: Step,
                   a1: TermId,
                   a2: Option<TermId>|
     -> Result<Step, CombError> {
        if let Some(f_tm) = f_opt {
            let map_app = {
                let a = cp.arena_mut();
                let cm = a.mk_const(C_STEP_RES_MAP_STATE, vec![tsrc, q, r, s_dst]);
                a.mk_app(cm, f_tm)
            };
            let s1 = cp.app_eq(map_app, h_src)?;
            let s2 = use_step_res_map_state_lemma(cp, h_map, kind, tsrc, q, r, s_dst, f_tm, a1, a2)?;
            cp.trans_chain(&[base_eq, s1, s2])
        } else {
            cp.trans(base_eq, h_src)
        }
    };

    let rw_sr1 = |cp: &mut CombProof<'_>, eq1: Step| -> Result<Step, CombError> {
        let ctx = {
            let a = cp.arena_mut();
            let t_sr1 = ty_step_res(a, sa, q, r);
            let v = a.mk_fvar(95, t_sr1);
            let cc = a.mk_const(C_STEP_RES_CASE, vec![sa, q, r, b]);
            let app = mk_app_many(a, cc, &[v, on_ret, on_req, on_tau, on_flt]);
            mk_lam(a, 95, t_sr1, app)
        };
        cp.rewrite_ctx(ctx, eq1)
    };

    let _ = sr1;

    // 1. StepRet rv_c
    let br_ret = {
        let h_ex = cp.assume(ex_ret);
        let h_e = cp.assume(eq_ret);
        let e1 = lift_eq(cp, eq_sr1, f1_opt, sa, 0, step_res_map_state_ret, h_e, rv_c, None)?;
        let e2 = lift_eq(cp, eq_sr2, f2_opt, sb, 0, step_res_map_state_ret, h_e, rv_c, None)?;
        let rw = rw_sr1(cp, e1)?;
        let red = use_step_res_case_ret(cp, step_res_case_ret, sa, q, r, b, rv_c, on_ret, on_req, on_tau, on_flt)?;
        let bt = cp.beta(on_ret, rv_c)?;
        let tc = cp.trans_chain(&[rw, red, bt])?;
        let g = cp.eq_mp_rev(tc, e2)?;
        cp.exists_elim(l, h_ex, 70, r, g)?
    };

    // 2. StepReq sv_c qv_c
    let br_req = {
        let h_ex_s = cp.assume(ex_req);
        let h_ex_q = cp.assume(ex_req_q);
        let h_e = cp.assume(eq_req);
        let e1 = lift_eq(cp, eq_sr1, f1_opt, sa, 1, step_res_map_state_req, h_e, sv_c, Some(qv_c))?;
        let e2 = lift_eq(cp, eq_sr2, f2_opt, sb, 1, step_res_map_state_req, h_e, sv_c, Some(qv_c))?;
        let x1_n = match f1_opt {
            Some(f1) => cp.arena_mut().mk_app(f1, sv_c),
            None => sv_c,
        };
        let x2_n = match f2_opt {
            Some(f2) => cp.arena_mut().mk_app(f2, sv_c),
            None => sv_c,
        };
        let r_n = on_state(cp, sv_c)?;
        let cj = cp.conj(l, e2, r_n)?;
        let pred_ex = {
            let a = cp.arena_mut();
            let sr2_ty = ty_step_res(a, sb, q, r);
            let z2 = a.mk_fvar(23, sb);
            let c_req2 = a.mk_const(C_STEP_REQ, vec![sb, q, r]);
            let a_req2 = mk_app2(a, c_req2, z2, qv_c);
            let eq = a.mk_eq_typed(sr2_ty, sr2, a_req2);
            let rn = mk_app2(a, rel_tm, x1_n, z2);
            let cnd = mk_c_and(a, eq, rn);
            mk_lam(a, 23, sb, cnd)
        };
        let ex_w = cp.exists_intro(l, sb, pred_ex, x2_n, cj)?;
        let rw = rw_sr1(cp, e1)?;
        let red = use_step_res_case_req(cp, step_res_case_req, sa, q, r, b, x1_n, qv_c, on_ret, on_req, on_tau, on_flt)?;
        let bt = cp.beta_reduce_n(on_req, &[x1_n, qv_c])?;
        let tc = cp.trans_chain(&[rw, red, bt])?;
        let g = cp.eq_mp_rev(tc, ex_w)?;
        let g_q = cp.exists_elim(l, h_ex_q, 72, q, g)?;
        cp.exists_elim(l, h_ex_s, 71, tsrc, g_q)?
    };

    // 3. StepTau sv_c
    let br_tau = {
        let h_ex = cp.assume(ex_tau);
        let h_e = cp.assume(eq_tau);
        let e1 = lift_eq(cp, eq_sr1, f1_opt, sa, 2, step_res_map_state_tau, h_e, sv_c, None)?;
        let e2 = lift_eq(cp, eq_sr2, f2_opt, sb, 2, step_res_map_state_tau, h_e, sv_c, None)?;
        let x1_n = match f1_opt {
            Some(f1) => cp.arena_mut().mk_app(f1, sv_c),
            None => sv_c,
        };
        let x2_n = match f2_opt {
            Some(f2) => cp.arena_mut().mk_app(f2, sv_c),
            None => sv_c,
        };
        let r_n = on_state(cp, sv_c)?;
        let cj = cp.conj(l, e2, r_n)?;
        let pred_ex = {
            let a = cp.arena_mut();
            let sr2_ty = ty_step_res(a, sb, q, r);
            let z2 = a.mk_fvar(23, sb);
            let c_tau2 = a.mk_const(C_STEP_TAU, vec![sb, q, r]);
            let a_tau2 = a.mk_app(c_tau2, z2);
            let eq = a.mk_eq_typed(sr2_ty, sr2, a_tau2);
            let rn = mk_app2(a, rel_tm, x1_n, z2);
            let cnd = mk_c_and(a, eq, rn);
            mk_lam(a, 23, sb, cnd)
        };
        let ex_w = cp.exists_intro(l, sb, pred_ex, x2_n, cj)?;
        let rw = rw_sr1(cp, e1)?;
        let red = use_step_res_case_tau(cp, step_res_case_tau, sa, q, r, b, x1_n, on_ret, on_req, on_tau, on_flt)?;
        let bt = cp.beta(on_tau, x1_n)?;
        let tc = cp.trans_chain(&[rw, red, bt])?;
        let g = cp.eq_mp_rev(tc, ex_w)?;
        cp.exists_elim(l, h_ex, 71, tsrc, g)?
    };

    // 4. StepFault ev_c
    let br_flt = {
        let h_ex = cp.assume(ex_flt);
        let h_e = cp.assume(eq_flt);
        let e1 = lift_eq(cp, eq_sr1, f1_opt, sa, 3, step_res_map_state_fault, h_e, ev_c, None)?;
        let e2 = lift_eq(cp, eq_sr2, f2_opt, sb, 3, step_res_map_state_fault, h_e, ev_c, None)?;
        let rw = rw_sr1(cp, e1)?;
        let red = use_step_res_case_fault(cp, step_res_case_fault, sa, q, r, b, ev_c, on_ret, on_req, on_tau, on_flt)?;
        let bt = cp.beta(on_flt, ev_c)?;
        let tc = cp.trans_chain(&[rw, red, bt])?;
        let g = cp.eq_mp_rev(tc, e2)?;
        cp.exists_elim(l, h_ex, 73, fe, g)?
    };

    let a_dtf = cp.assume(d_tf);
    let o1 = or_elim_disch(cp, l, a_dtf, ex_tau, br_tau, ex_flt, br_flt)?;
    let a_drtf = cp.assume(d_rtf);
    let o2 = or_elim_disch(cp, l, a_drtf, ex_req, br_req, d_tf, o1)?;
    or_elim_disch(cp, l, sr_cases, ex_ret, br_ret, d_rtf, o2)
}

#[allow(clippy::too_many_arguments)]
fn admit_monad_laws(
    core: &mut Core,
    pc: &ProofCombinatorHashes,
    itree_ret_unfold: Hash,
    itree_bind_unfold: Hash,
    itree_init_mk: Hash,
    itree_recover_mk: Hash,
    itree_step_mk: Hash,
    step_res_case_ret: Hash,
    step_res_case_req: Hash,
    step_res_case_tau: Hash,
    step_res_case_fault: Hash,
    step_res_cases: Hash,
    step_res_map_state_ret: Hash,
    step_res_map_state_req: Hash,
    step_res_map_state_tau: Hash,
    step_res_map_state_fault: Hash,
    step_res_map_state_unfold: Hash,
    itree_fwd_sim_unfold: Hash,
    itree_sim_implies_trace_refines: Hash,
    itree_refines_antisym_equiv: Hash,
) -> Result<(Hash, Hash, Hash), CombError> {
    let l: &LogicHashes = &pc.na.nl.logic;

    // ------------------------------------------------------------------------
    // 1. itree_bind_ret_right: ITreeTraceEquiv sig H (itree_bind m itree_ret) m w
    // ------------------------------------------------------------------------
    let itree_bind_ret_right = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s1, q, p, ta, w, u, opt_p, a_u, st_b, sig, h, m, wv, ret_k, bind_m) = {
            let a = cp.arena_mut();
            let s1 = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let ta = a.ty_var(3);
            let w = a.ty_var(4);
            let u = ty_unit(a);
            let opt_p = ty_option(a, p);
            let a_u = ty_pair(a, ta, u);
            let st_b = ty_sum(a, s1, a_u);
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let m_ty = ty_itree(a, s1, q, p, ta);
            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let m = a.mk_fvar(2, m_ty);
            let wv = a.mk_fvar(3, w);
            let ret_k = a.mk_const(C_ITREE_RET, vec![q, p, ta]);
            let c_bind = a.mk_const(C_ITREE_BIND, vec![s1, u, q, p, ta, ta]);
            let bind_m = mk_app2(a, c_bind, m, ret_k);
            (s1, q, p, ta, w, u, opt_p, a_u, st_b, sig, h, m, wv, ret_k, bind_m)
        };

        let (u_bind, init_st, rec_fn, step_fn) =
            use_itree_bind_unfold(cp, itree_bind_unfold, s1, u, q, p, ta, ta, m, ret_k)?;
        let c_in_b = cp.arena_mut().mk_const(C_ITREE_INIT, vec![st_b, q, p, ta]);
        let a_in_b = cp.app_eq(c_in_b, u_bind)?;
        let mk_in_b = use_itree_init_mk(cp, itree_init_mk, st_b, q, p, ta, init_st, rec_fn, step_fn)?;
        let init_bind_eq = cp.trans(a_in_b, mk_in_b)?;
        let c_rc_b = cp.arena_mut().mk_const(C_ITREE_RECOVER, vec![st_b, q, p, ta]);
        let a_rc_b = cp.app_eq(c_rc_b, u_bind)?;
        let mk_rc_b = use_itree_recover_mk(cp, itree_recover_mk, st_b, q, p, ta, init_st, rec_fn, step_fn)?;
        let rec_bind_eq = cp.trans(a_rc_b, mk_rc_b)?;
        let c_st_b = cp.arena_mut().mk_const(C_ITREE_STEP, vec![st_b, q, p, ta]);
        let a_st_b = cp.app_eq(c_st_b, u_bind)?;
        let mk_st_b = use_itree_step_mk(cp, itree_step_mk, st_b, q, p, ta, init_st, rec_fn, step_fn)?;
        let step_bind_eq = cp.trans(a_st_b, mk_st_b)?;

        // Prove `ITreeStep bind_m (Inl x1) prep = StepResMapState Inl (ITreeStep m x1 prep)` for arbitrary (x1, prep)!
        let prove_bind_step_inl = |cp: &mut CombProof<'_>, x1: TermId, prep: TermId| -> Result<Step, CombError> {
            let inl_x1 = mk_inl(cp.arena_mut(), s1, a_u, x1);
            let r_ix = cp.refl(inl_x1)?;
            let r_pr = cp.refl(prep)?;
            let a1 = cp.mk_comb(step_bind_eq, r_ix)?;
            let a2 = cp.mk_comb(a1, r_pr)?;
            let b_st = cp.beta_reduce_n(step_fn, &[inl_x1, prep])?;
            let sc_tm = match cp.arena().terms.get(b_st.concl)?.clone() {
                holw_core::hol::TermKind::App(_, rhs) => rhs,
                _ => return Err(CombError::Rule("expected eq in b_st")),
            };
            let (st_inl, st_inr) = match cp.arena().terms.get(sc_tm)?.clone() {
                holw_core::hol::TermKind::App(f, inr_f) => match cp.arena().terms.get(f)?.clone() {
                    holw_core::hol::TermKind::App(_, inl_f) => (inl_f, inr_f),
                    _ => return Err(CombError::Rule("expected sum_case")),
                },
                _ => return Err(CombError::Rule("expected sum_case")),
            };
            let sres_b = ty_step_res(cp.arena_mut(), st_b, q, ta);
            let red_sc = sum_case_inl_step(cp, pc, s1, a_u, sres_b, st_inl, st_inr, x1)?;
            let b_inl = cp.beta(st_inl, x1)?;
            let eq_case = cp.trans_chain(&[a2, b_st, red_sc, b_inl])?;
            let case_rhs = match cp.arena().terms.get(eq_case.concl)?.clone() {
                holw_core::hol::TermKind::App(_, rhs) => rhs,
                _ => return Err(CombError::Rule("expected eq in eq_case")),
            };
            let (on_ret, on_req, on_tau, on_flt) = extract_step_res_case_branches(cp.arena(), case_rhs)?;

            // Now prove `on_ret = StepRet` by fun_ext (for each av: StepResMapState lift (step (itree_ret av) () prep) = StepRet av)!
            let av = cp.arena_mut().mk_fvar(40, ta);
            let (u_r, r_in, r_rc, r_st) = use_itree_ret_unfold(cp, itree_ret_unfold, q, p, ta, av)?;
            let ret_av = cp.arena_mut().mk_app(ret_k, av);
            let c_in_r = cp.arena_mut().mk_const(C_ITREE_INIT, vec![u, q, p, ta]);
            let a_r_in = cp.app_eq(c_in_r, u_r)?;
            let mk_r_in = use_itree_init_mk(cp, itree_init_mk, u, q, p, ta, r_in, r_rc, r_st)?;
            let eq_r_in = cp.trans(a_r_in, mk_r_in)?;
            let c_st_r = cp.arena_mut().mk_const(C_ITREE_STEP, vec![u, q, p, ta]);
            let a_r_st = cp.app_eq(c_st_r, u_r)?;
            let mk_r_st = use_itree_step_mk(cp, itree_step_mk, u, q, p, ta, r_in, r_rc, r_st)?;
            let eq_r_st = cp.trans(a_r_st, mk_r_st)?;
            let eq_r_app1 = cp.mk_comb(eq_r_st, eq_r_in)?;
            let eq_r_app2 = cp.mk_comb(eq_r_app1, r_pr)?;
            let b_r = cp.beta_reduce_n(r_st, &[r_in, prep])?;
            let eq_ka_first = cp.trans(eq_r_app2, b_r)?;
            let lift_a = {
                let a = cp.arena_mut();
                let x2v = a.mk_fvar(15, u);
                let pr_ax = mk_pair(a, ta, u, av, x2v);
                let inr_ax = mk_inr(a, s1, a_u, pr_ax);
                mk_lam(a, 15, u, inr_ax)
            };
            let map_c = cp.arena_mut().mk_const(C_STEP_RES_MAP_STATE, vec![u, q, ta, st_b]);
            let map_lift = cp.arena_mut().mk_app(map_c, lift_a);
            let m_eq1 = cp.app_eq(map_lift, eq_ka_first)?;
            let m_eq2 = use_step_res_map_state_lemma(
                cp,
                step_res_map_state_ret,
                0,
                u,
                q,
                ta,
                st_b,
                lift_a,
                av,
                None,
            )?;
            let b_on_ret = cp.beta(on_ret, av)?;
            let pw_ret = cp.trans_chain(&[b_on_ret, m_eq1, m_eq2])?;
            let c_sret_b = cp.arena_mut().mk_const(C_STEP_RET, vec![st_b, q, ta]);
            let on_ret_eq = cp.fun_ext_from_pointwise(ta, sres_b, 40, on_ret, c_sret_b, pw_ret)?;

            // Replace on_ret with C_STEP_RET inside StepResCase, which is literally `StepResMapState Inl (step m x1 prep)`!
            let m_sr = {
                let a = cp.arena_mut();
                let cs = a.mk_const(C_ITREE_STEP, vec![s1, q, p, ta]);
                let ms = a.mk_app(cs, m);
                mk_app2(a, ms, x1, prep)
            };
            let inl_fn = cp.arena_mut().mk_const(crate::proof_combinators::C_INL, vec![s1, a_u]);
            let c_sc = cp.arena_mut().mk_const(C_STEP_RES_CASE, vec![s1, q, ta, sres_b]);
            let r_msr = cp.refl(m_sr)?;
            let r_req = cp.refl(on_req)?;
            let r_tau = cp.refl(on_tau)?;
            let r_flt = cp.refl(on_flt)?;
            let sc_rw = cp.app_many_eq(c_sc, &[r_msr, on_ret_eq, r_req, r_tau, r_flt])?;

            // Unfold StepResMapState Inl m_sr -> matches `sc_rw` RHS up to `on_req` / `on_tau` (which already use Inl)!
            let u_map_inl = {
                let concl = {
                    let a = cp.arena_mut();
                    let v0 = a.ty_var(0);
                    let v1 = a.ty_var(1);
                    let v2 = a.ty_var(2);
                    let v3 = a.ty_var(3);
                    let tres1 = ty_step_res(a, v0, v1, v2);
                    let tres2 = ty_step_res(a, v3, v1, v2);
                    let f_t = a.ty_fun(v0, v3);
                    let vf = a.mk_fvar(0, f_t);
                    let vsr = a.mk_fvar(1, tres1);
                    let cm = a.mk_const(C_STEP_RES_MAP_STATE, vec![v0, v1, v2, v3]);
                    let lhs = mk_app2(a, cm, vf, vsr);
                    let cc = a.mk_const(C_STEP_RES_CASE, vec![v0, v1, v2, tres2]);
                    let c_r2 = a.mk_const(C_STEP_RET, vec![v3, v1, v2]);
                    let c_q2 = a.mk_const(C_STEP_REQ, vec![v3, v1, v2]);
                    let c_t2 = a.mk_const(C_STEP_TAU, vec![v3, v1, v2]);
                    let c_f2 = a.mk_const(C_STEP_FAULT, vec![v3, v1, v2]);
                    let z0 = a.mk_fvar(10, v0);
                    let z1 = a.mk_fvar(11, v1);
                    let fz = a.mk_app(vf, z0);
                    let orq_body = mk_app2(a, c_q2, fz, z1);
                    let orq = mk_lam_many(a, &[(10, v0), (11, v1)], orq_body);
                    let ot_body = a.mk_app(c_t2, fz);
                    let ot = mk_lam(a, 10, v0, ot_body);
                    let rhs = mk_app_many(a, cc, &[vsr, c_r2, orq, ot, c_f2]);
                    a.mk_eq_typed(tres2, lhs, rhs)
                };
                let f_t = cp.arena_mut().ty_fun(s1, st_b);
                let t_sr1 = ty_step_res(cp.arena_mut(), s1, q, ta);
                cp.use_lemma(
                    step_res_map_state_unfold,
                    concl,
                    vec![(0, s1), (1, q), (2, ta), (3, st_b)],
                    vec![(0, f_t, inl_fn), (1, t_sr1, m_sr)],
                )?
            };
            let _ = ret_av;
            let u_map_sym = cp.sym(u_map_inl)?;
            cp.trans_chain(&[eq_case, sc_rw, u_map_sym])
        };

        // Helper: `ITreeRecover bind_m (Inl x1) = Inl (ITreeRecover m x1)`
        let prove_bind_rec_inl = |cp: &mut CombProof<'_>, x1: TermId| -> Result<Step, CombError> {
            let inl_x1 = mk_inl(cp.arena_mut(), s1, a_u, x1);
            let r_ix = cp.refl(inl_x1)?;
            let a1 = cp.mk_comb(rec_bind_eq, r_ix)?;
            let b_rc = cp.beta(rec_fn, inl_x1)?;
            let sc_tm = match cp.arena().terms.get(b_rc.concl)?.clone() {
                holw_core::hol::TermKind::App(_, rhs) => rhs,
                _ => return Err(CombError::Rule("expected eq in b_rc")),
            };
            let (rc_inl, rc_inr) = match cp.arena().terms.get(sc_tm)?.clone() {
                holw_core::hol::TermKind::App(f, inr_f) => match cp.arena().terms.get(f)?.clone() {
                    holw_core::hol::TermKind::App(_, inl_f) => (inl_f, inr_f),
                    _ => return Err(CombError::Rule("expected sum_case")),
                },
                _ => return Err(CombError::Rule("expected sum_case")),
            };
            let red_sc = sum_case_inl_step(cp, pc, s1, a_u, st_b, rc_inl, rc_inr, x1)?;
            let b_inl = cp.beta(rc_inl, x1)?;
            cp.trans_chain(&[a1, b_rc, red_sc, b_inl])
        };

        let inl_fn = cp.arena_mut().mk_const(crate::proof_combinators::C_INL, vec![s1, a_u]);

        // Direction 1: R_fwd (z1, z2) := z1 = Inl z2
        let r_fwd = {
            let a = cp.arena_mut();
            let z1 = a.mk_fvar(50, st_b);
            let z2 = a.mk_fvar(51, s1);
            let inl_z2 = mk_inl(a, s1, a_u, z2);
            let eq = a.mk_eq_typed(st_b, z1, inl_z2);
            mk_lam_many(a, &[(50, st_b), (51, s1)], eq)
        };
        let sim_fwd = {
            let u_fs = use_itree_fwd_sim_unfold(cp, itree_fwd_sim_unfold, st_b, s1, q, p, ta, r_fwd, bind_m, m)?;
            let m_init = {
                let a = cp.arena_mut();
                let ci = a.mk_const(C_ITREE_INIT, vec![s1, q, p, ta]);
                a.mk_app(ci, m)
            };
            let b_init_tm = cp.arena_mut().mk_app(c_in_b, bind_m);
            let b_init = cp.beta_reduce_n(r_fwd, &[b_init_tm, m_init])?;
            let init_ok = cp.eq_mp_rev(b_init, init_bind_eq)?;

            let z1 = cp.arena_mut().mk_fvar(10, st_b);
            let z2 = cp.arena_mut().mk_fvar(11, s1);
            let prep = cp.arena_mut().mk_fvar(12, opt_p);
            let r_hyp_tm = mk_app2(cp.arena_mut(), r_fwd, z1, z2);
            let h_r_raw = cp.assume(r_hyp_tm);
            let b_r = cp.beta_reduce_n(r_fwd, &[z1, z2])?;
            let h_z1_eq = cp.eq_mp(b_r, h_r_raw)?; // z1 = Inl z2

            // rec_ok
            let rec_z1 = {
                let a = cp.arena_mut();
                let rc_b = a.mk_app(c_rc_b, bind_m);
                a.mk_app(rc_b, z1)
            };
            let rec_z2 = {
                let a = cp.arena_mut();
                let cr = a.mk_const(C_ITREE_RECOVER, vec![s1, q, p, ta]);
                let cr_m = a.mk_app(cr, m);
                a.mk_app(cr_m, z2)
            };
            let rc_b_m = cp.arena_mut().mk_app(c_rc_b, bind_m);
            let rc_rw = cp.app_eq(rc_b_m, h_z1_eq)?;
            let rc_inl = prove_bind_rec_inl(cp, z2)?;
            let rc_eq = cp.trans(rc_rw, rc_inl)?;
            let b_rc_out = cp.beta_reduce_n(r_fwd, &[rec_z1, rec_z2])?;
            let rec_ok = cp.eq_mp_rev(b_rc_out, rc_eq)?;

            // step_match
            let sr1 = {
                let a = cp.arena_mut();
                let ms = a.mk_app(c_st_b, bind_m);
                mk_app2(a, ms, z1, prep)
            };
            let sr2 = {
                let a = cp.arena_mut();
                let cs = a.mk_const(C_ITREE_STEP, vec![s1, q, p, ta]);
                let ms = a.mk_app(cs, m);
                mk_app2(a, ms, z2, prep)
            };
            let st_b_m = cp.arena_mut().mk_app(c_st_b, bind_m);
            let r_pr = cp.refl(prep)?;
            let a_st_z1 = cp.app_eq(st_b_m, h_z1_eq)?;
            let eq_sr1_1 = cp.mk_comb(a_st_z1, r_pr)?;
            let eq_sr1_2 = prove_bind_step_inl(cp, z2, prep)?;
            let eq_sr1 = cp.trans(eq_sr1_1, eq_sr1_2)?;
            let eq_sr2 = cp.refl(sr2)?;
            let sm = prove_mapped_step_match(
                cp,
                l,
                step_res_case_ret,
                step_res_case_req,
                step_res_case_tau,
                step_res_case_fault,
                step_res_cases,
                step_res_map_state_ret,
                step_res_map_state_req,
                step_res_map_state_tau,
                step_res_map_state_fault,
                s1,
                st_b,
                s1,
                q,
                ta,
                r_fwd,
                sr2,
                sr1,
                sr2,
                eq_sr1,
                eq_sr2,
                Some(inl_fn),
                None,
                |cp, sv| {
                    let ix = mk_inl(cp.arena_mut(), s1, a_u, sv);
                    let b_n = cp.beta_reduce_n(r_fwd, &[ix, sv])?;
                    let r_ix = cp.refl(ix)?;
                    cp.eq_mp_rev(b_n, r_ix)
                },
            )?;
            let fa_p = cp.forall_intro(l, 12, opt_p, sm)?;
            let both = cp.conj(l, rec_ok, fa_p)?;
            let imp = cp.disch(l, r_hyp_tm, both)?;
            let fa_all = cp.forall_intro_many(l, &[(10, st_b), (11, s1)], imp)?;
            let cj = cp.conj(l, init_ok, fa_all)?;
            cp.eq_mp_rev(u_fs, cj)?
        };

        // Direction 2: R_bwd (z2, z1) := z1 = Inl z2
        let r_bwd = {
            let a = cp.arena_mut();
            let z2 = a.mk_fvar(50, s1);
            let z1 = a.mk_fvar(51, st_b);
            let inl_z2 = mk_inl(a, s1, a_u, z2);
            let eq = a.mk_eq_typed(st_b, z1, inl_z2);
            mk_lam_many(a, &[(50, s1), (51, st_b)], eq)
        };
        let sim_bwd = {
            let u_fs = use_itree_fwd_sim_unfold(cp, itree_fwd_sim_unfold, s1, st_b, q, p, ta, r_bwd, m, bind_m)?;
            let m_init = {
                let a = cp.arena_mut();
                let ci = a.mk_const(C_ITREE_INIT, vec![s1, q, p, ta]);
                a.mk_app(ci, m)
            };
            let b_init_tm = cp.arena_mut().mk_app(c_in_b, bind_m);
            let b_init = cp.beta_reduce_n(r_bwd, &[m_init, b_init_tm])?;
            let init_ok = cp.eq_mp_rev(b_init, init_bind_eq)?;

            let z2 = cp.arena_mut().mk_fvar(10, s1);
            let z1 = cp.arena_mut().mk_fvar(11, st_b);
            let prep = cp.arena_mut().mk_fvar(12, opt_p);
            let r_hyp_tm = mk_app2(cp.arena_mut(), r_bwd, z2, z1);
            let h_r_raw = cp.assume(r_hyp_tm);
            let b_r = cp.beta_reduce_n(r_bwd, &[z2, z1])?;
            let h_z1_eq = cp.eq_mp(b_r, h_r_raw)?; // z1 = Inl z2

            let rec_z1 = {
                let a = cp.arena_mut();
                let rc_b = a.mk_app(c_rc_b, bind_m);
                a.mk_app(rc_b, z1)
            };
            let rec_z2 = {
                let a = cp.arena_mut();
                let cr = a.mk_const(C_ITREE_RECOVER, vec![s1, q, p, ta]);
                let cr_m = a.mk_app(cr, m);
                a.mk_app(cr_m, z2)
            };
            let rc_b_m = cp.arena_mut().mk_app(c_rc_b, bind_m);
            let rc_rw = cp.app_eq(rc_b_m, h_z1_eq)?;
            let rc_inl = prove_bind_rec_inl(cp, z2)?;
            let rc_eq = cp.trans(rc_rw, rc_inl)?;
            let b_rc_out = cp.beta_reduce_n(r_bwd, &[rec_z2, rec_z1])?;
            let rec_ok = cp.eq_mp_rev(b_rc_out, rc_eq)?;

            let sr1 = {
                let a = cp.arena_mut();
                let cs = a.mk_const(C_ITREE_STEP, vec![s1, q, p, ta]);
                let ms = a.mk_app(cs, m);
                mk_app2(a, ms, z2, prep)
            };
            let sr2 = {
                let a = cp.arena_mut();
                let ms = a.mk_app(c_st_b, bind_m);
                mk_app2(a, ms, z1, prep)
            };
            let eq_sr1 = cp.refl(sr1)?;
            let st_b_m = cp.arena_mut().mk_app(c_st_b, bind_m);
            let r_pr = cp.refl(prep)?;
            let a_st_z1 = cp.app_eq(st_b_m, h_z1_eq)?;
            let eq_sr2_1 = cp.mk_comb(a_st_z1, r_pr)?;
            let eq_sr2_2 = prove_bind_step_inl(cp, z2, prep)?;
            let eq_sr2 = cp.trans(eq_sr2_1, eq_sr2_2)?;
            let sm = prove_mapped_step_match(
                cp,
                l,
                step_res_case_ret,
                step_res_case_req,
                step_res_case_tau,
                step_res_case_fault,
                step_res_cases,
                step_res_map_state_ret,
                step_res_map_state_req,
                step_res_map_state_tau,
                step_res_map_state_fault,
                s1,
                s1,
                st_b,
                q,
                ta,
                r_bwd,
                sr1,
                sr1,
                sr2,
                eq_sr1,
                eq_sr2,
                None,
                Some(inl_fn),
                |cp, sv| {
                    let ix = mk_inl(cp.arena_mut(), s1, a_u, sv);
                    let b_n = cp.beta_reduce_n(r_bwd, &[sv, ix])?;
                    let r_ix = cp.refl(ix)?;
                    cp.eq_mp_rev(b_n, r_ix)
                },
            )?;
            let fa_p = cp.forall_intro(l, 12, opt_p, sm)?;
            let both = cp.conj(l, rec_ok, fa_p)?;
            let imp = cp.disch(l, r_hyp_tm, both)?;
            let fa_all = cp.forall_intro_many(l, &[(10, s1), (11, st_b)], imp)?;
            let cj = cp.conj(l, init_ok, fa_all)?;
            cp.eq_mp_rev(u_fs, cj)?
        };

        let ref12 = use_sim_implies_refines(
            cp, l, itree_sim_implies_trace_refines, st_b, s1, q, p, ta, w, sig, h, r_fwd, bind_m, m, wv, sim_fwd,
        )?;
        let ref21 = use_sim_implies_refines(
            cp, l, itree_sim_implies_trace_refines, s1, st_b, q, p, ta, w, sig, h, r_bwd, m, bind_m, wv, sim_bwd,
        )?;
        use_refines_antisym_equiv(
            cp, l, itree_refines_antisym_equiv, st_b, s1, q, p, ta, w, sig, h, bind_m, m, wv, ref12, ref21,
        )
    })?;

    // ------------------------------------------------------------------------
    // 2. itree_bind_ret_left:
    //    ITreeRecover (k a) (ITreeInit (k a)) = ITreeInit (k a) ==>
    //    ITreeTraceEquiv sig H (itree_bind (itree_ret a) k) (k a) w
    // ------------------------------------------------------------------------
    let itree_bind_ret_left = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s2, q, p, ta, tb, w, u, opt_p, a_s2, st_b, sig, h, av, k, wv, ret_a, ka, bind_m, ka_init, rec_init_hyp) = {
            let a = cp.arena_mut();
            let s2 = a.ty_var(0);
            let q = a.ty_var(1);
            let p = a.ty_var(2);
            let ta = a.ty_var(3);
            let tb = a.ty_var(4);
            let w = a.ty_var(5);
            let u = ty_unit(a);
            let opt_p = ty_option(a, p);
            let a_s2 = ty_pair(a, ta, s2);
            let st_b = ty_sum(a, u, a_s2);
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let ka_ty = ty_itree(a, s2, q, p, tb);
            let k_ty = a.ty_fun(ta, ka_ty);
            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let av = a.mk_fvar(2, ta);
            let k = a.mk_fvar(3, k_ty);
            let wv = a.mk_fvar(4, w);
            let c_ret = a.mk_const(C_ITREE_RET, vec![q, p, ta]);
            let ret_a = a.mk_app(c_ret, av);
            let ka = a.mk_app(k, av);
            let c_bind = a.mk_const(C_ITREE_BIND, vec![u, s2, q, p, ta, tb]);
            let bind_m = mk_app2(a, c_bind, ret_a, k);
            let c_in2 = a.mk_const(C_ITREE_INIT, vec![s2, q, p, tb]);
            let ka_init = a.mk_app(c_in2, ka);
            let c_rc2 = a.mk_const(C_ITREE_RECOVER, vec![s2, q, p, tb]);
            let rc2_ka = a.mk_app(c_rc2, ka);
            let ka_rec_init = a.mk_app(rc2_ka, ka_init);
            let rec_init_hyp = a.mk_eq_typed(s2, ka_rec_init, ka_init);
            (s2, q, p, ta, tb, w, u, opt_p, a_s2, st_b, sig, h, av, k, wv, ret_a, ka, bind_m, ka_init, rec_init_hyp)
        };

        let h_rec_init = cp.assume(rec_init_hyp);
        let (u_bind, init_st, rec_fn, step_fn) =
            use_itree_bind_unfold(cp, itree_bind_unfold, u, s2, q, p, ta, tb, ret_a, k)?;
        let (u_ret, r_in, r_rc, r_st) = use_itree_ret_unfold(cp, itree_ret_unfold, q, p, ta, av)?;

        let c_in_b = cp.arena_mut().mk_const(C_ITREE_INIT, vec![st_b, q, p, tb]);
        let c_rc_b = cp.arena_mut().mk_const(C_ITREE_RECOVER, vec![st_b, q, p, tb]);
        let c_st_b = cp.arena_mut().mk_const(C_ITREE_STEP, vec![st_b, q, p, tb]);
        let c_in_u = cp.arena_mut().mk_const(C_ITREE_INIT, vec![u, q, p, ta]);
        let c_rc_u = cp.arena_mut().mk_const(C_ITREE_RECOVER, vec![u, q, p, ta]);
        let c_st_u = cp.arena_mut().mk_const(C_ITREE_STEP, vec![u, q, p, ta]);

        let a_in_u = cp.app_eq(c_in_u, u_ret)?;
        let mk_in_u = use_itree_init_mk(cp, itree_init_mk, u, q, p, ta, r_in, r_rc, r_st)?;
        let ret_init_eq = cp.trans(a_in_u, mk_in_u)?;
        let a_rc_u = cp.app_eq(c_rc_u, u_ret)?;
        let mk_rc_u = use_itree_recover_mk(cp, itree_recover_mk, u, q, p, ta, r_in, r_rc, r_st)?;
        let ret_rec_eq = cp.trans(a_rc_u, mk_rc_u)?;
        let a_st_u = cp.app_eq(c_st_u, u_ret)?;
        let mk_st_u = use_itree_step_mk(cp, itree_step_mk, u, q, p, ta, r_in, r_rc, r_st)?;
        let ret_step_eq = cp.trans(a_st_u, mk_st_u)?;

        let inl_c = cp.arena_mut().mk_const(crate::proof_combinators::C_INL, vec![u, a_s2]);
        let a_in_b = cp.app_eq(c_in_b, u_bind)?;
        let mk_in_b = use_itree_init_mk(cp, itree_init_mk, st_b, q, p, tb, init_st, rec_fn, step_fn)?;
        let inl_r_in = cp.app_eq(inl_c, ret_init_eq)?;
        let init_bind_eq = cp.trans_chain(&[a_in_b, mk_in_b, inl_r_in])?;
        let a_rc_b = cp.app_eq(c_rc_b, u_bind)?;
        let mk_rc_b = use_itree_recover_mk(cp, itree_recover_mk, st_b, q, p, tb, init_st, rec_fn, step_fn)?;
        let rec_bind_eq = cp.trans(a_rc_b, mk_rc_b)?;
        let a_st_b = cp.app_eq(c_st_b, u_bind)?;
        let mk_st_b = use_itree_step_mk(cp, itree_step_mk, st_b, q, p, tb, init_st, rec_fn, step_fn)?;
        let step_bind_eq = cp.trans(a_st_b, mk_st_b)?;

        let uv = mk_unit_val(cp.arena_mut());
        let inl_u = mk_inl(cp.arena_mut(), u, a_s2, uv);
        let lift_a = {
            let a = cp.arena_mut();
            let x2v = a.mk_fvar(15, s2);
            let pr = mk_pair(a, ta, s2, av, x2v);
            let inr = mk_inr(a, u, a_s2, pr);
            mk_lam(a, 15, s2, inr)
        };

        // Helper: `ITreeRecover bind_m (Inl ()) = Inl ()`
        let rec_bind_inl_u = {
            let r_iu = cp.refl(inl_u)?;
            let a1 = cp.mk_comb(rec_bind_eq, r_iu)?;
            let b_rc = cp.beta(rec_fn, inl_u)?;
            let sc_tm = match cp.arena().terms.get(b_rc.concl)?.clone() {
                holw_core::hol::TermKind::App(_, rhs) => rhs,
                _ => return Err(CombError::Rule("expected eq in b_rc")),
            };
            let (rc_inl, rc_inr) = match cp.arena().terms.get(sc_tm)?.clone() {
                holw_core::hol::TermKind::App(f, inr_f) => match cp.arena().terms.get(f)?.clone() {
                    holw_core::hol::TermKind::App(_, inl_f) => (inl_f, inr_f),
                    _ => return Err(CombError::Rule("expected sum_case")),
                },
                _ => return Err(CombError::Rule("expected sum_case")),
            };
            let red_sc = sum_case_inl_step(cp, pc, u, a_s2, st_b, rc_inl, rc_inr, uv)?;
            let b_inl = cp.beta(rc_inl, uv)?;
            let r_uv = cp.refl(uv)?;
            let rc_u_1 = cp.mk_comb(ret_rec_eq, r_uv)?;
            let rc_u_2 = cp.beta(r_rc, uv)?;
            let rc_u_eq = cp.trans(rc_u_1, rc_u_2)?;
            let inl_rw = cp.app_eq(inl_c, rc_u_eq)?;
            cp.trans_chain(&[a1, b_rc, red_sc, b_inl, inl_rw])?
        };

        // Helper: `ITreeRecover bind_m (Inr (av, x2)) = Inr (av, ITreeRecover ka x2)`
        let prove_rec_bind_inr = |cp: &mut CombProof<'_>, x2: TermId| -> Result<Step, CombError> {
            let pr = mk_pair(cp.arena_mut(), ta, s2, av, x2);
            let inr_pr = mk_inr(cp.arena_mut(), u, a_s2, pr);
            let r_ip = cp.refl(inr_pr)?;
            let a1 = cp.mk_comb(rec_bind_eq, r_ip)?;
            let b_rc = cp.beta(rec_fn, inr_pr)?;
            let sc_tm = match cp.arena().terms.get(b_rc.concl)?.clone() {
                holw_core::hol::TermKind::App(_, rhs) => rhs,
                _ => return Err(CombError::Rule("expected eq in b_rc")),
            };
            let (rc_inl, rc_inr) = match cp.arena().terms.get(sc_tm)?.clone() {
                holw_core::hol::TermKind::App(f, inr_f) => match cp.arena().terms.get(f)?.clone() {
                    holw_core::hol::TermKind::App(_, inl_f) => (inl_f, inr_f),
                    _ => return Err(CombError::Rule("expected sum_case")),
                },
                _ => return Err(CombError::Rule("expected sum_case")),
            };
            let red_sc = sum_case_inr_step(cp, pc, u, a_s2, st_b, rc_inl, rc_inr, pr)?;
            let b_inr = cp.beta(rc_inr, pr)?;
            let fst_eq = cp.fst_pair(l, ta, s2, av, x2)?;
            let snd_eq = cp.snd_pair(l, ta, s2, av, x2)?;
            let c_rc2 = cp.arena_mut().mk_const(C_ITREE_RECOVER, vec![s2, q, p, tb]);
            let k_fst = cp.app_eq(k, fst_eq)?;
            let rc_k = cp.app_eq(c_rc2, k_fst)?;
            let rc_x2 = cp.mk_comb(rc_k, snd_eq)?;
            let c_pr = cp.arena_mut().mk_const(crate::logic::C_PAIR, vec![ta, s2]);
            let pr_eq = cp.app2_eq(c_pr, fst_eq, rc_x2)?;
            let c_inr = cp.arena_mut().mk_const(crate::proof_combinators::C_INR, vec![u, a_s2]);
            let inr_eq = cp.app_eq(c_inr, pr_eq)?;
            cp.trans_chain(&[a1, b_rc, red_sc, b_inr, inr_eq])
        };

        // Helper: `ITreeStep bind_m (Inl ()) prep = StepResMapState lift_a (ITreeStep ka ka_init prep)`
        let prove_step_bind_inl_u = |cp: &mut CombProof<'_>, prep: TermId| -> Result<Step, CombError> {
            let r_iu = cp.refl(inl_u)?;
            let r_pr = cp.refl(prep)?;
            let a1 = cp.mk_comb(step_bind_eq, r_iu)?;
            let a2 = cp.mk_comb(a1, r_pr)?;
            let b_st = cp.beta_reduce_n(step_fn, &[inl_u, prep])?;
            let sc_tm = match cp.arena().terms.get(b_st.concl)?.clone() {
                holw_core::hol::TermKind::App(_, rhs) => rhs,
                _ => return Err(CombError::Rule("expected eq in b_st")),
            };
            let (st_inl, st_inr) = match cp.arena().terms.get(sc_tm)?.clone() {
                holw_core::hol::TermKind::App(f, inr_f) => match cp.arena().terms.get(f)?.clone() {
                    holw_core::hol::TermKind::App(_, inl_f) => (inl_f, inr_f),
                    _ => return Err(CombError::Rule("expected sum_case")),
                },
                _ => return Err(CombError::Rule("expected sum_case")),
            };
            let sres_b = ty_step_res(cp.arena_mut(), st_b, q, tb);
            let red_sc = sum_case_inl_step(cp, pc, u, a_s2, sres_b, st_inl, st_inr, uv)?;
            let b_inl = cp.beta(st_inl, uv)?;
            let case_rhs = match cp.arena().terms.get(b_inl.concl)?.clone() {
                holw_core::hol::TermKind::App(_, rhs) => rhs,
                _ => return Err(CombError::Rule("expected eq in b_inl")),
            };
            let (on_ret, on_req, on_tau, on_flt) = extract_step_res_case_branches(cp.arena(), case_rhs)?;
            let r_uv = cp.refl(uv)?;
            let st_u_1 = cp.mk_comb(ret_step_eq, r_uv)?;
            let st_u_2 = cp.mk_comb(st_u_1, r_pr)?;
            let st_u_3 = cp.beta_reduce_n(r_st, &[uv, prep])?;
            let st_u_eq = cp.trans(st_u_2, st_u_3)?;
            let c_sc = cp.arena_mut().mk_const(C_STEP_RES_CASE, vec![u, q, ta, sres_b]);
            let r_or = cp.refl(on_ret)?;
            let r_oq = cp.refl(on_req)?;
            let r_ot = cp.refl(on_tau)?;
            let r_of = cp.refl(on_flt)?;
            let rw_sc = cp.app_many_eq(c_sc, &[st_u_eq, r_or, r_oq, r_ot, r_of])?;
            let red_ret = use_step_res_case_ret(cp, step_res_case_ret, u, q, ta, sres_b, av, on_ret, on_req, on_tau, on_flt)?;
            let b_ret = cp.beta(on_ret, av)?;
            cp.trans_chain(&[a2, b_st, red_sc, b_inl, rw_sc, red_ret, b_ret])
        };

        // Helper: `ITreeStep bind_m (Inr (av, x2)) prep = StepResMapState lift_a (ITreeStep ka x2 prep)`
        let prove_step_bind_inr = |cp: &mut CombProof<'_>, x2: TermId, prep: TermId| -> Result<Step, CombError> {
            let pr = mk_pair(cp.arena_mut(), ta, s2, av, x2);
            let inr_pr = mk_inr(cp.arena_mut(), u, a_s2, pr);
            let r_ip = cp.refl(inr_pr)?;
            let r_pr = cp.refl(prep)?;
            let a1 = cp.mk_comb(step_bind_eq, r_ip)?;
            let a2 = cp.mk_comb(a1, r_pr)?;
            let b_st = cp.beta_reduce_n(step_fn, &[inr_pr, prep])?;
            let sc_tm = match cp.arena().terms.get(b_st.concl)?.clone() {
                holw_core::hol::TermKind::App(_, rhs) => rhs,
                _ => return Err(CombError::Rule("expected eq in b_st")),
            };
            let (st_inl, st_inr) = match cp.arena().terms.get(sc_tm)?.clone() {
                holw_core::hol::TermKind::App(f, inr_f) => match cp.arena().terms.get(f)?.clone() {
                    holw_core::hol::TermKind::App(_, inl_f) => (inl_f, inr_f),
                    _ => return Err(CombError::Rule("expected sum_case")),
                },
                _ => return Err(CombError::Rule("expected sum_case")),
            };
            let sres_b = ty_step_res(cp.arena_mut(), st_b, q, tb);
            let red_sc = sum_case_inr_step(cp, pc, u, a_s2, sres_b, st_inl, st_inr, pr)?;
            let b_inr = cp.beta(st_inr, pr)?;
            let fst_eq = cp.fst_pair(l, ta, s2, av, x2)?;
            let snd_eq = cp.snd_pair(l, ta, s2, av, x2)?;
            let lift_eq = {
                let x2v = cp.arena_mut().mk_fvar(15, s2);
                let c_pr = cp.arena_mut().mk_const(crate::logic::C_PAIR, vec![ta, s2]);
                let c_inr = cp.arena_mut().mk_const(crate::proof_combinators::C_INR, vec![u, a_s2]);
                let r_x2 = cp.refl(x2v)?;
                let p_eq = cp.app2_eq(c_pr, fst_eq, r_x2)?;
                let i_eq = cp.app_eq(c_inr, p_eq)?;
                cp.abs(15, s2, i_eq)?
            };
            let c_st2 = cp.arena_mut().mk_const(C_ITREE_STEP, vec![s2, q, p, tb]);
            let k_fst = cp.app_eq(k, fst_eq)?;
            let st_k = cp.app_eq(c_st2, k_fst)?;
            let sr_1 = cp.mk_comb(st_k, snd_eq)?;
            let sr_eq = cp.mk_comb(sr_1, r_pr)?;
            let c_map = cp.arena_mut().mk_const(C_STEP_RES_MAP_STATE, vec![s2, q, tb, st_b]);
            let map_eq = cp.app2_eq(c_map, lift_eq, sr_eq)?;
            cp.trans_chain(&[a2, b_st, red_sc, b_inr, map_eq])
        };

        // Relation R_fwd (z1, z2) := (z1 = Inl () ∧ z2 = ka_init) ∨ z1 = Inr (av, z2)
        let r_fwd = {
            let a = cp.arena_mut();
            let z1 = a.mk_fvar(50, st_b);
            let z2 = a.mk_fvar(51, s2);
            let e1 = a.mk_eq_typed(st_b, z1, inl_u);
            let e2 = a.mk_eq_typed(s2, z2, ka_init);
            let eq_l = mk_c_and(a, e1, e2);
            let pr_az = mk_pair(a, ta, s2, av, z2);
            let inr_z = mk_inr(a, u, a_s2, pr_az);
            let eq_r = a.mk_eq_typed(st_b, z1, inr_z);
            let body = mk_c_or(a, eq_l, eq_r);
            mk_lam_many(a, &[(50, st_b), (51, s2)], body)
        };
        let r_bwd = {
            let a = cp.arena_mut();
            let z2 = a.mk_fvar(50, s2);
            let z1 = a.mk_fvar(51, st_b);
            let e1 = a.mk_eq_typed(st_b, z1, inl_u);
            let e2 = a.mk_eq_typed(s2, z2, ka_init);
            let eq_l = mk_c_and(a, e1, e2);
            let pr_az = mk_pair(a, ta, s2, av, z2);
            let inr_z = mk_inr(a, u, a_s2, pr_az);
            let eq_r = a.mk_eq_typed(st_b, z1, inr_z);
            let body = mk_c_or(a, eq_l, eq_r);
            mk_lam_many(a, &[(50, s2), (51, st_b)], body)
        };

        let prove_dir = |cp: &mut CombProof<'_>, forward: bool| -> Result<Step, CombError> {
            let (sa, sb, ma, mb, rel) = if forward {
                (st_b, s2, bind_m, ka, r_fwd)
            } else {
                (s2, st_b, ka, bind_m, r_bwd)
            };
            let u_fs = use_itree_fwd_sim_unfold(cp, itree_fwd_sim_unfold, sa, sb, q, p, tb, rel, ma, mb)?;
            let bind_init_tm = cp.arena_mut().mk_app(c_in_b, bind_m);
            let r_kain = cp.refl(ka_init)?;
            let init_l = cp.conj(l, init_bind_eq, r_kain)?;
            let init_r_tm = {
                let a = cp.arena_mut();
                let pr_ki = mk_pair(a, ta, s2, av, ka_init);
                let inr_kain = mk_inr(a, u, a_s2, pr_ki);
                a.mk_eq_typed(st_b, bind_init_tm, inr_kain)
            };
            let init_or = cp.or_intro_l(l, init_l, init_r_tm)?;
            let b_init = if forward {
                cp.beta_reduce_n(rel, &[bind_init_tm, ka_init])?
            } else {
                cp.beta_reduce_n(rel, &[ka_init, bind_init_tm])?
            };
            let init_ok = cp.eq_mp_rev(b_init, init_or)?;

            let (z1, z2) = if forward {
                let a = cp.arena_mut();
                (a.mk_fvar(10, st_b), a.mk_fvar(11, s2))
            } else {
                let a = cp.arena_mut();
                (a.mk_fvar(11, st_b), a.mk_fvar(10, s2))
            };
            let prep = cp.arena_mut().mk_fvar(12, opt_p);
            let r_hyp_tm = if forward {
                mk_app2(cp.arena_mut(), rel, z1, z2)
            } else {
                mk_app2(cp.arena_mut(), rel, z2, z1)
            };
            let h_r_raw = cp.assume(r_hyp_tm);
            let b_r = if forward {
                cp.beta_reduce_n(rel, &[z1, z2])?
            } else {
                cp.beta_reduce_n(rel, &[z2, z1])?
            };
            let h_or = cp.eq_mp(b_r, h_r_raw)?;
            let (dl_tm, dr_tm) = dest_or_term(cp.arena(), h_or.concl)?;

            let mk_r_inr = |cp: &mut CombProof<'_>, x2_t: TermId, eq_z: Step| -> Result<Step, CombError> {
                let z_t = match cp.arena().terms.get(eq_z.concl)?.clone() {
                    holw_core::hol::TermKind::App(f, _) => match cp.arena().terms.get(f)?.clone() {
                        holw_core::hol::TermKind::App(_, lhs) => lhs,
                        _ => return Err(CombError::Rule("expected eq")),
                    },
                    _ => return Err(CombError::Rule("expected eq")),
                };
                let dl_o = {
                    let a = cp.arena_mut();
                    let e1 = a.mk_eq_typed(st_b, z_t, inl_u);
                    let e2 = a.mk_eq_typed(s2, x2_t, ka_init);
                    mk_c_and(a, e1, e2)
                };
                let or_s = cp.or_intro_r(l, dl_o, eq_z)?;
                let bt = if forward {
                    cp.beta_reduce_n(rel, &[z_t, x2_t])?
                } else {
                    cp.beta_reduce_n(rel, &[x2_t, z_t])?
                };
                cp.eq_mp_rev(bt, or_s)
            };

            let (rc_b_m, rec_z1, c_rc2, rc2_ka, rec_z2, st_b_m, sr_b_tm, c_st2, st2_ka, sr_k_tm) = {
                let a = cp.arena_mut();
                let rc_b_m = a.mk_app(c_rc_b, bind_m);
                let rec_z1 = a.mk_app(rc_b_m, z1);
                let c_rc2 = a.mk_const(C_ITREE_RECOVER, vec![s2, q, p, tb]);
                let rc2_ka = a.mk_app(c_rc2, ka);
                let rec_z2 = a.mk_app(rc2_ka, z2);
                let st_b_m = a.mk_app(c_st_b, bind_m);
                let sr_b_tm = mk_app2(a, st_b_m, z1, prep);
                let c_st2 = a.mk_const(C_ITREE_STEP, vec![s2, q, p, tb]);
                let st2_ka = a.mk_app(c_st2, ka);
                let sr_k_tm = mk_app2(a, st2_ka, z2, prep);
                (rc_b_m, rec_z1, c_rc2, rc2_ka, rec_z2, st_b_m, sr_b_tm, c_st2, st2_ka, sr_k_tm)
            };
            let _ = (c_rc2, c_st2);

            // Case L: z1 = Inl () ∧ z2 = ka_init
            let br_l = {
                let h_l = cp.assume(dl_tm);
                let eq_z1 = cp.conj_l(l, h_l)?;
                let eq_z2 = cp.conj_r(l, h_l)?;
                let a_rc_z1 = cp.app_eq(rc_b_m, eq_z1)?;
                let rc_z1_eq = cp.trans(a_rc_z1, rec_bind_inl_u)?;
                let a_rc_z2 = cp.app_eq(rc2_ka, eq_z2)?;
                let rc_z2_eq = cp.trans(a_rc_z2, h_rec_init)?;
                let rc_cj = cp.conj(l, rc_z1_eq, rc_z2_eq)?;
                let dr_o = {
                    let a = cp.arena_mut();
                    let pr_r2 = mk_pair(a, ta, s2, av, rec_z2);
                    let inr = mk_inr(a, u, a_s2, pr_r2);
                    a.mk_eq_typed(st_b, rec_z1, inr)
                };
                let rc_or = cp.or_intro_l(l, rc_cj, dr_o)?;
                let b_rc = if forward {
                    cp.beta_reduce_n(rel, &[rec_z1, rec_z2])?
                } else {
                    cp.beta_reduce_n(rel, &[rec_z2, rec_z1])?
                };
                let rec_ok = cp.eq_mp_rev(b_rc, rc_or)?;

                let r_pr = cp.refl(prep)?;
                let a_st_z1 = cp.app_eq(st_b_m, eq_z1)?;
                let eq_sr_b_1 = cp.mk_comb(a_st_z1, r_pr)?;
                let eq_sr_b_2 = prove_step_bind_inl_u(cp, prep)?;
                let eq_sr_b = cp.trans(eq_sr_b_1, eq_sr_b_2)?;
                let a_st_z2 = cp.app_eq(st2_ka, eq_z2)?;
                let eq_sr_k = cp.mk_comb(a_st_z2, r_pr)?;
                let src_sr = mk_app2(cp.arena_mut(), st2_ka, ka_init, prep);
                let (sr1, sr2, eq1, eq2, f1, f2) = if forward {
                    (sr_b_tm, sr_k_tm, eq_sr_b, eq_sr_k, Some(lift_a), None)
                } else {
                    (sr_k_tm, sr_b_tm, eq_sr_k, eq_sr_b, None, Some(lift_a))
                };
                let sm = prove_mapped_step_match(
                    cp, l, step_res_case_ret, step_res_case_req, step_res_case_tau, step_res_case_fault,
                    step_res_cases, step_res_map_state_ret, step_res_map_state_req, step_res_map_state_tau,
                    step_res_map_state_fault, s2, sa, sb, q, tb, rel, src_sr, sr1, sr2, eq1, eq2, f1, f2,
                    |cp, sv| {
                        let b_l = cp.beta(lift_a, sv)?;
                        mk_r_inr(cp, sv, b_l)
                    },
                )?;
                let fa_p = cp.forall_intro(l, 12, opt_p, sm)?;
                cp.conj(l, rec_ok, fa_p)?
            };

            // Case R: z1 = Inr (av, z2)
            let br_r = {
                let eq_z1 = cp.assume(dr_tm);
                let a_rc_z1 = cp.app_eq(rc_b_m, eq_z1)?;
                let rc_inr = prove_rec_bind_inr(cp, z2)?;
                let rc_z1_eq = cp.trans(a_rc_z1, rc_inr)?;
                let rec_ok = mk_r_inr(cp, rec_z2, rc_z1_eq)?;

                let r_pr = cp.refl(prep)?;
                let a_st_z1 = cp.app_eq(st_b_m, eq_z1)?;
                let eq_sr_b_1 = cp.mk_comb(a_st_z1, r_pr)?;
                let eq_sr_b_2 = prove_step_bind_inr(cp, z2, prep)?;
                let eq_sr_b = cp.trans(eq_sr_b_1, eq_sr_b_2)?;
                let eq_sr_k = cp.refl(sr_k_tm)?;
                let (sr1, sr2, eq1, eq2, f1, f2) = if forward {
                    (sr_b_tm, sr_k_tm, eq_sr_b, eq_sr_k, Some(lift_a), None)
                } else {
                    (sr_k_tm, sr_b_tm, eq_sr_k, eq_sr_b, None, Some(lift_a))
                };
                let sm = prove_mapped_step_match(
                    cp, l, step_res_case_ret, step_res_case_req, step_res_case_tau, step_res_case_fault,
                    step_res_cases, step_res_map_state_ret, step_res_map_state_req, step_res_map_state_tau,
                    step_res_map_state_fault, s2, sa, sb, q, tb, rel, sr_k_tm, sr1, sr2, eq1, eq2, f1, f2,
                    |cp, sv| {
                        let b_l = cp.beta(lift_a, sv)?;
                        mk_r_inr(cp, sv, b_l)
                    },
                )?;
                let fa_p = cp.forall_intro(l, 12, opt_p, sm)?;
                cp.conj(l, rec_ok, fa_p)?
            };

            let both = or_elim_disch(cp, l, h_or, dl_tm, br_l, dr_tm, br_r)?;
            let imp = cp.disch(l, r_hyp_tm, both)?;
            let fa_all = cp.forall_intro_many(l, &[(10, sa), (11, sb)], imp)?;
            let cj = cp.conj(l, init_ok, fa_all)?;
            cp.eq_mp_rev(u_fs, cj)
        };

        let sim_fwd = prove_dir(cp, true)?;
        let sim_bwd = prove_dir(cp, false)?;
        let ref12 = use_sim_implies_refines(
            cp, l, itree_sim_implies_trace_refines, st_b, s2, q, p, tb, w, sig, h, r_fwd, bind_m, ka, wv, sim_fwd,
        )?;
        let ref21 = use_sim_implies_refines(
            cp, l, itree_sim_implies_trace_refines, s2, st_b, q, p, tb, w, sig, h, r_bwd, ka, bind_m, wv, sim_bwd,
        )?;
        let eq_g = use_refines_antisym_equiv(
            cp, l, itree_refines_antisym_equiv, st_b, s2, q, p, tb, w, sig, h, bind_m, ka, wv, ref12, ref21,
        )?;
        cp.disch(l, rec_init_hyp, eq_g)
    })?;

    // ------------------------------------------------------------------------
    // 3. itree_bind_assoc:
    //    ITreeTraceEquiv sig H (itree_bind (itree_bind m k1) k2) (itree_bind m (λa. itree_bind (k1 a) k2)) w
    // ------------------------------------------------------------------------
    let itree_bind_assoc = admit_factored_thm(core, register_effects_v2_sigs, |cp| {
        let (s1, s2, s3, q, p, ta, tb, tc, w, opt_p, a_s2, st12, b_s3, st_l, st23, a_st23, st_r, sig, h, m, k1, k2, wv, m12, lhs_m, k_rhs, rhs_m) = {
            let a = cp.arena_mut();
            let s1 = a.ty_var(0);
            let s2 = a.ty_var(1);
            let s3 = a.ty_var(2);
            let q = a.ty_var(3);
            let p = a.ty_var(4);
            let ta = a.ty_var(5);
            let tb = a.ty_var(6);
            let tc = a.ty_var(7);
            let w = a.ty_var(8);
            let opt_p = ty_option(a, p);
            let a_s2 = ty_pair(a, ta, s2);
            let st12 = ty_sum(a, s1, a_s2);
            let b_s3 = ty_pair(a, tb, s3);
            let st_l = ty_sum(a, st12, b_s3);
            let st23 = ty_sum(a, s2, b_s3);
            let a_st23 = ty_pair(a, ta, st23);
            let st_r = ty_sum(a, s1, a_st23);
            let sig_ty = ty_eff_sig(a, q, p);
            let h_ty = ty_handler(a, w, q, p);
            let m_ty = ty_itree(a, s1, q, p, ta);
            let k1_ret = ty_itree(a, s2, q, p, tb);
            let k1_ty = a.ty_fun(ta, k1_ret);
            let k2_ret = ty_itree(a, s3, q, p, tc);
            let k2_ty = a.ty_fun(tb, k2_ret);
            let sig = a.mk_fvar(0, sig_ty);
            let h = a.mk_fvar(1, h_ty);
            let m = a.mk_fvar(2, m_ty);
            let k1 = a.mk_fvar(3, k1_ty);
            let k2 = a.mk_fvar(4, k2_ty);
            let wv = a.mk_fvar(5, w);
            let c_b12 = a.mk_const(C_ITREE_BIND, vec![s1, s2, q, p, ta, tb]);
            let m12 = mk_app2(a, c_b12, m, k1);
            let c_bl = a.mk_const(C_ITREE_BIND, vec![st12, s3, q, p, tb, tc]);
            let lhs_m = mk_app2(a, c_bl, m12, k2);
            let av = a.mk_fvar(90, ta);
            let k1a = a.mk_app(k1, av);
            let c_b23 = a.mk_const(C_ITREE_BIND, vec![s2, s3, q, p, tb, tc]);
            let b23 = mk_app2(a, c_b23, k1a, k2);
            let k_rhs = mk_lam(a, 90, ta, b23);
            let c_br = a.mk_const(C_ITREE_BIND, vec![s1, st23, q, p, ta, tc]);
            let rhs_m = mk_app2(a, c_br, m, k_rhs);
            (s1, s2, s3, q, p, ta, tb, tc, w, opt_p, a_s2, st12, b_s3, st_l, st23, a_st23, st_r, sig, h, m, k1, k2, wv, m12, lhs_m, k_rhs, rhs_m)
        };

        // Helper: unfold any `bind ma kb` into (init_eq, rec_eq, step_eq, rec_fn, step_fn)
        let unfold_bind_all = |cp: &mut CombProof<'_>, sa: TypeId, sb: TypeId, qa: TypeId, qb: TypeId, ma: TermId, kb: TermId|
            -> Result<(Step, Step, Step, TermId, TermId), CombError>
        {
            let st_ab = {
                let a = cp.arena_mut();
                let pr = ty_pair(a, qa, sb);
                ty_sum(a, sa, pr)
            };
            let (u_b, in_b, rc_b, st_b) = use_itree_bind_unfold(cp, itree_bind_unfold, sa, sb, q, p, qa, qb, ma, kb)?;
            let c_in = cp.arena_mut().mk_const(C_ITREE_INIT, vec![st_ab, q, p, qb]);
            let c_rc = cp.arena_mut().mk_const(C_ITREE_RECOVER, vec![st_ab, q, p, qb]);
            let c_st = cp.arena_mut().mk_const(C_ITREE_STEP, vec![st_ab, q, p, qb]);
            let a_in = cp.app_eq(c_in, u_b)?;
            let mk_in = use_itree_init_mk(cp, itree_init_mk, st_ab, q, p, qb, in_b, rc_b, st_b)?;
            let in_eq = cp.trans(a_in, mk_in)?;
            let a_rc = cp.app_eq(c_rc, u_b)?;
            let mk_rc = use_itree_recover_mk(cp, itree_recover_mk, st_ab, q, p, qb, in_b, rc_b, st_b)?;
            let rc_eq = cp.trans(a_rc, mk_rc)?;
            let a_st = cp.app_eq(c_st, u_b)?;
            let mk_st = use_itree_step_mk(cp, itree_step_mk, st_ab, q, p, qb, in_b, rc_b, st_b)?;
            let st_eq = cp.trans(a_st, mk_st)?;
            Ok((in_eq, rc_eq, st_eq, rc_b, st_b))
        };

        let (in_12, rc_12, st_12, rc_fn_12, st_fn_12) = unfold_bind_all(cp, s1, s2, ta, tb, m, k1)?;
        let (in_l, rc_l, st_l_eq, rc_fn_l, st_fn_l) = unfold_bind_all(cp, st12, s3, tb, tc, m12, k2)?;
        let (in_r, rc_r, st_r_eq, rc_fn_r, st_fn_r) = unfold_bind_all(cp, s1, st23, ta, tc, m, k_rhs)?;

        let inl_st12_c = cp.arena_mut().mk_const(crate::proof_combinators::C_INL, vec![st12, b_s3]);
        let inl_in12 = cp.app_eq(inl_st12_c, in_12)?;
        let init_l_eq = cp.trans(in_l, inl_in12)?;

        // State relation R_assoc(sl, sr):
        //   (∃ x1. sl = Inl (Inl x1) ∧ sr = Inl x1)
        //   ∨ ((∃ a x2. sl = Inl (Inr (a, x2)) ∧ sr = Inr (a, Inl x2))
        //      ∨ (∃ a b x3. sl = Inr (b, x3) ∧ sr = Inr (a, Inr (b, x3))))
        let mk_rel_body = |a: &mut HolArena, sl: TermId, sr: TermId| -> TermId {
            let x1 = a.mk_fvar(160, s1);
            let av = a.mk_fvar(161, ta);
            let x2 = a.mk_fvar(162, s2);
            let bv = a.mk_fvar(163, tb);
            let x3 = a.mk_fvar(164, s3);
            let inl_x1 = mk_inl(a, s1, a_s2, x1);
            let l1 = mk_inl(a, st12, b_s3, inl_x1);
            let r1 = mk_inl(a, s1, a_st23, x1);
            let e1_l = a.mk_eq_typed(st_l, sl, l1);
            let e1_r = a.mk_eq_typed(st_r, sr, r1);
            let cj1 = mk_c_and(a, e1_l, e1_r);
            let c1 = mk_c_exists(a, 160, s1, cj1);
            let pr_ax2 = mk_pair(a, ta, s2, av, x2);
            let inr_ax2 = mk_inr(a, s1, a_s2, pr_ax2);
            let l2 = mk_inl(a, st12, b_s3, inr_ax2);
            let inl_x2 = mk_inl(a, s2, b_s3, x2);
            let pr_aix2 = mk_pair(a, ta, st23, av, inl_x2);
            let r2 = mk_inr(a, s1, a_st23, pr_aix2);
            let e2_l = a.mk_eq_typed(st_l, sl, l2);
            let e2_r = a.mk_eq_typed(st_r, sr, r2);
            let cj2 = mk_c_and(a, e2_l, e2_r);
            let ex2_2 = mk_c_exists(a, 162, s2, cj2);
            let c2 = mk_c_exists(a, 161, ta, ex2_2);
            let pr_bx3 = mk_pair(a, tb, s3, bv, x3);
            let l3 = mk_inr(a, st12, b_s3, pr_bx3);
            let inr_bx3 = mk_inr(a, s2, b_s3, pr_bx3);
            let pr_abx3 = mk_pair(a, ta, st23, av, inr_bx3);
            let r3 = mk_inr(a, s1, a_st23, pr_abx3);
            let e3_l = a.mk_eq_typed(st_l, sl, l3);
            let e3_r = a.mk_eq_typed(st_r, sr, r3);
            let cj3 = mk_c_and(a, e3_l, e3_r);
            let ex3_3 = mk_c_exists(a, 164, s3, cj3);
            let ex3_b = mk_c_exists(a, 163, tb, ex3_3);
            let c3 = mk_c_exists(a, 161, ta, ex3_b);
            let d23 = mk_c_or(a, c2, c3);
            mk_c_or(a, c1, d23)
        };
        let r_fwd = {
            let a = cp.arena_mut();
            let sl = a.mk_fvar(50, st_l);
            let sr = a.mk_fvar(51, st_r);
            let b_tm = mk_rel_body(a, sl, sr);
            mk_lam_many(a, &[(50, st_l), (51, st_r)], b_tm)
        };
        let r_bwd = {
            let a = cp.arena_mut();
            let sr = a.mk_fvar(50, st_r);
            let sl = a.mk_fvar(51, st_l);
            let b_tm = mk_rel_body(a, sl, sr);
            mk_lam_many(a, &[(50, st_r), (51, st_l)], b_tm)
        };

        let intro_r1 = |cp: &mut CombProof<'_>, forward: bool, sl: TermId, sr: TermId, x1: TermId, eq_l: Step, eq_r: Step| -> Result<Step, CombError> {
            let cj = cp.conj(l, eq_l, eq_r)?;
            let pred = {
                let a = cp.arena_mut();
                let z = a.mk_fvar(160, s1);
                let inl_z = mk_inl(a, s1, a_s2, z);
                let l1 = mk_inl(a, st12, b_s3, inl_z);
                let r1 = mk_inl(a, s1, a_st23, z);
                let el = a.mk_eq_typed(st_l, sl, l1);
                let er = a.mk_eq_typed(st_r, sr, r1);
                let body = mk_c_and(a, el, er);
                mk_lam(a, 160, s1, body)
            };
            let ex = cp.exists_intro(l, s1, pred, x1, cj)?;
            let body = mk_rel_body(cp.arena_mut(), sl, sr);
            let (_, d23) = dest_or_term(cp.arena(), body)?;
            let or_s = cp.or_intro_l(l, ex, d23)?;
            let (rel, args) = if forward { (r_fwd, [sl, sr]) } else { (r_bwd, [sr, sl]) };
            let bt = cp.beta_reduce_n(rel, &args)?;
            cp.eq_mp_rev(bt, or_s)
        };
        let intro_r2 = |cp: &mut CombProof<'_>, forward: bool, sl: TermId, sr: TermId, av: TermId, x2: TermId, eq_l: Step, eq_r: Step| -> Result<Step, CombError> {
            let cj = cp.conj(l, eq_l, eq_r)?;
            let (p_x2, p_a) = {
                let a = cp.arena_mut();
                let z2 = a.mk_fvar(162, s2);
                let za = a.mk_fvar(161, ta);
                let pr_v = mk_pair(a, ta, s2, av, z2);
                let inr_v = mk_inr(a, s1, a_s2, pr_v);
                let l2_v = mk_inl(a, st12, b_s3, inr_v);
                let inl_z2 = mk_inl(a, s2, b_s3, z2);
                let pr_rv = mk_pair(a, ta, st23, av, inl_z2);
                let r2_v = mk_inr(a, s1, a_st23, pr_rv);
                let el_v = a.mk_eq_typed(st_l, sl, l2_v);
                let er_v = a.mk_eq_typed(st_r, sr, r2_v);
                let cj_v = mk_c_and(a, el_v, er_v);
                let p_x2 = mk_lam(a, 162, s2, cj_v);
                let pr_a = mk_pair(a, ta, s2, za, z2);
                let inr_a = mk_inr(a, s1, a_s2, pr_a);
                let l2_a = mk_inl(a, st12, b_s3, inr_a);
                let pr_ra = mk_pair(a, ta, st23, za, inl_z2);
                let r2_a = mk_inr(a, s1, a_st23, pr_ra);
                let el_a = a.mk_eq_typed(st_l, sl, l2_a);
                let er_a = a.mk_eq_typed(st_r, sr, r2_a);
                let cj_a = mk_c_and(a, el_a, er_a);
                let ex_a = mk_c_exists(a, 162, s2, cj_a);
                let p_a = mk_lam(a, 161, ta, ex_a);
                (p_x2, p_a)
            };
            let ex2 = cp.exists_intro(l, s2, p_x2, x2, cj)?;
            let exa = cp.exists_intro(l, ta, p_a, av, ex2)?;
            let body = mk_rel_body(cp.arena_mut(), sl, sr);
            let (c1, d23) = dest_or_term(cp.arena(), body)?;
            let (_, c3) = dest_or_term(cp.arena(), d23)?;
            let o1 = cp.or_intro_l(l, exa, c3)?;
            let or_s = cp.or_intro_r(l, c1, o1)?;
            let (rel, args) = if forward { (r_fwd, [sl, sr]) } else { (r_bwd, [sr, sl]) };
            let bt = cp.beta_reduce_n(rel, &args)?;
            cp.eq_mp_rev(bt, or_s)
        };
        let intro_r3 = |cp: &mut CombProof<'_>, forward: bool, sl: TermId, sr: TermId, av: TermId, bv: TermId, x3: TermId, eq_l: Step, eq_r: Step| -> Result<Step, CombError> {
            let cj = cp.conj(l, eq_l, eq_r)?;
            let (p_x3, p_b, p_a) = {
                let a = cp.arena_mut();
                let z3 = a.mk_fvar(164, s3);
                let zb = a.mk_fvar(163, tb);
                let za = a.mk_fvar(161, ta);
                let pr_bv = mk_pair(a, tb, s3, bv, z3);
                let l3_v = mk_inr(a, st12, b_s3, pr_bv);
                let inr_bv = mk_inr(a, s2, b_s3, pr_bv);
                let pr_rv = mk_pair(a, ta, st23, av, inr_bv);
                let r3_v = mk_inr(a, s1, a_st23, pr_rv);
                let el_v = a.mk_eq_typed(st_l, sl, l3_v);
                let er_v = a.mk_eq_typed(st_r, sr, r3_v);
                let cj_v = mk_c_and(a, el_v, er_v);
                let p_x3 = mk_lam(a, 164, s3, cj_v);
                let pr_zb = mk_pair(a, tb, s3, zb, z3);
                let l3_b = mk_inr(a, st12, b_s3, pr_zb);
                let inr_zb = mk_inr(a, s2, b_s3, pr_zb);
                let pr_rb = mk_pair(a, ta, st23, av, inr_zb);
                let r3_b = mk_inr(a, s1, a_st23, pr_rb);
                let el_b = a.mk_eq_typed(st_l, sl, l3_b);
                let er_b = a.mk_eq_typed(st_r, sr, r3_b);
                let cj_b = mk_c_and(a, el_b, er_b);
                let ex_b = mk_c_exists(a, 164, s3, cj_b);
                let p_b = mk_lam(a, 163, tb, ex_b);
                let pr_ra = mk_pair(a, ta, st23, za, inr_zb);
                let r3_a = mk_inr(a, s1, a_st23, pr_ra);
                let er_a = a.mk_eq_typed(st_r, sr, r3_a);
                let cj_a = mk_c_and(a, el_b, er_a);
                let ex_a1 = mk_c_exists(a, 164, s3, cj_a);
                let ex_a2 = mk_c_exists(a, 163, tb, ex_a1);
                let p_a = mk_lam(a, 161, ta, ex_a2);
                (p_x3, p_b, p_a)
            };
            let ex3 = cp.exists_intro(l, s3, p_x3, x3, cj)?;
            let exb = cp.exists_intro(l, tb, p_b, bv, ex3)?;
            let exa = cp.exists_intro(l, ta, p_a, av, exb)?;
            let body = mk_rel_body(cp.arena_mut(), sl, sr);
            let (c1, d23) = dest_or_term(cp.arena(), body)?;
            let (c2, _) = dest_or_term(cp.arena(), d23)?;
            let o1 = cp.or_intro_r(l, c2, exa)?;
            let or_s = cp.or_intro_r(l, c1, o1)?;
            let (rel, args) = if forward { (r_fwd, [sl, sr]) } else { (r_bwd, [sr, sl]) };
            let bt = cp.beta_reduce_n(rel, &args)?;
            cp.eq_mp_rev(bt, or_s)
        };

        // Helper: extract (inl_branch, inr_branch) from `sum_case x fl fr`
        let dest_sc = |a: &HolArena, tm: TermId| -> Result<(TermId, TermId), CombError> {
            match a.terms.get(tm)?.clone() {
                holw_core::hol::TermKind::App(f, inr_f) => match a.terms.get(f)?.clone() {
                    holw_core::hol::TermKind::App(_, inl_f) => Ok((inl_f, inr_f)),
                    _ => Err(CombError::Rule("expected sum_case")),
                },
                _ => Err(CombError::Rule("expected sum_case")),
            }
        };

        // Reduction helpers for bind `recover` on Inl/Inr
        let red_rec_inl = |cp: &mut CombProof<'_>, sa: TypeId, asb: TypeId, st_ab: TypeId, rc_eq: Step, rc_fn: TermId, x: TermId| -> Result<Step, CombError> {
            let ix = mk_inl(cp.arena_mut(), sa, asb, x);
            let r_ix = cp.refl(ix)?;
            let a1 = cp.mk_comb(rc_eq, r_ix)?;
            let bt = cp.beta(rc_fn, ix)?;
            let sc = match cp.arena().terms.get(bt.concl)?.clone() {
                holw_core::hol::TermKind::App(_, rhs) => rhs,
                _ => return Err(CombError::Rule("expected eq")),
            };
            let (fl, fr) = dest_sc(cp.arena(), sc)?;
            let sc_r = sum_case_inl_step(cp, pc, sa, asb, st_ab, fl, fr, x)?;
            let b_fl = cp.beta(fl, x)?;
            cp.trans_chain(&[a1, bt, sc_r, b_fl])
        };
        let red_rec_inr = |cp: &mut CombProof<'_>, sa: TypeId, qa: TypeId, sb: TypeId, qb: TypeId, st_ab: TypeId, rc_eq: Step, rc_fn: TermId, kb: TermId, av_t: TermId, xb: TermId| -> Result<Step, CombError> {
            let asb = ty_pair(cp.arena_mut(), qa, sb);
            let pr = mk_pair(cp.arena_mut(), qa, sb, av_t, xb);
            let ir = mk_inr(cp.arena_mut(), sa, asb, pr);
            let r_ir = cp.refl(ir)?;
            let a1 = cp.mk_comb(rc_eq, r_ir)?;
            let bt = cp.beta(rc_fn, ir)?;
            let sc = match cp.arena().terms.get(bt.concl)?.clone() {
                holw_core::hol::TermKind::App(_, rhs) => rhs,
                _ => return Err(CombError::Rule("expected eq")),
            };
            let (fl, fr) = dest_sc(cp.arena(), sc)?;
            let sc_r = sum_case_inr_step(cp, pc, sa, asb, st_ab, fl, fr, pr)?;
            let b_fr = cp.beta(fr, pr)?;
            let fst_e = cp.fst_pair(l, qa, sb, av_t, xb)?;
            let snd_e = cp.snd_pair(l, qa, sb, av_t, xb)?;
            let c_rc = cp.arena_mut().mk_const(C_ITREE_RECOVER, vec![sb, q, p, qb]);
            let kb_fst = cp.app_eq(kb, fst_e)?;
            let rc_kb = cp.app_eq(c_rc, kb_fst)?;
            let rc_xb = cp.mk_comb(rc_kb, snd_e)?;
            let c_pr = cp.arena_mut().mk_const(crate::logic::C_PAIR, vec![qa, sb]);
            let c_inr = cp.arena_mut().mk_const(crate::proof_combinators::C_INR, vec![sa, asb]);
            let pr_e = cp.app2_eq(c_pr, fst_e, rc_xb)?;
            let inr_e = cp.app_eq(c_inr, pr_e)?;
            cp.trans_chain(&[a1, bt, sc_r, b_fr, inr_e])
        };

        // Reduction helpers for bind `step` on Inl/Inr
        let red_step_inl = |cp: &mut CombProof<'_>, sa: TypeId, asb: TypeId, st_ab: TypeId, qb: TypeId, st_eq: Step, st_fn: TermId, x: TermId, prep: TermId| -> Result<Step, CombError> {
            let ix = mk_inl(cp.arena_mut(), sa, asb, x);
            let r_ix = cp.refl(ix)?;
            let r_pr = cp.refl(prep)?;
            let a0 = cp.mk_comb(st_eq, r_ix)?;
            let a1 = cp.mk_comb(a0, r_pr)?;
            let bt = cp.beta_reduce_n(st_fn, &[ix, prep])?;
            let sc = match cp.arena().terms.get(bt.concl)?.clone() {
                holw_core::hol::TermKind::App(_, rhs) => rhs,
                _ => return Err(CombError::Rule("expected eq")),
            };
            let (fl, fr) = dest_sc(cp.arena(), sc)?;
            let sres = ty_step_res(cp.arena_mut(), st_ab, q, qb);
            let sc_r = sum_case_inl_step(cp, pc, sa, asb, sres, fl, fr, x)?;
            let b_fl = cp.beta(fl, x)?;
            cp.trans_chain(&[a1, bt, sc_r, b_fl])
        };
        let red_step_inr = |cp: &mut CombProof<'_>, sa: TypeId, qa: TypeId, sb: TypeId, qb: TypeId, st_ab: TypeId, st_eq: Step, st_fn: TermId, kb: TermId, av_t: TermId, xb: TermId, prep: TermId| -> Result<(Step, TermId), CombError> {
            let asb = ty_pair(cp.arena_mut(), qa, sb);
            let pr = mk_pair(cp.arena_mut(), qa, sb, av_t, xb);
            let ir = mk_inr(cp.arena_mut(), sa, asb, pr);
            let r_ir = cp.refl(ir)?;
            let r_pr = cp.refl(prep)?;
            let a0 = cp.mk_comb(st_eq, r_ir)?;
            let a1 = cp.mk_comb(a0, r_pr)?;
            let bt = cp.beta_reduce_n(st_fn, &[ir, prep])?;
            let sc = match cp.arena().terms.get(bt.concl)?.clone() {
                holw_core::hol::TermKind::App(_, rhs) => rhs,
                _ => return Err(CombError::Rule("expected eq")),
            };
            let (fl, fr) = dest_sc(cp.arena(), sc)?;
            let sres = ty_step_res(cp.arena_mut(), st_ab, q, qb);
            let sc_r = sum_case_inr_step(cp, pc, sa, asb, sres, fl, fr, pr)?;
            let b_fr = cp.beta(fr, pr)?;
            let fst_e = cp.fst_pair(l, qa, sb, av_t, xb)?;
            let snd_e = cp.snd_pair(l, qa, sb, av_t, xb)?;
            let lift_eq = {
                let zv = cp.arena_mut().mk_fvar(15, sb);
                let c_pr = cp.arena_mut().mk_const(crate::logic::C_PAIR, vec![qa, sb]);
                let c_inr = cp.arena_mut().mk_const(crate::proof_combinators::C_INR, vec![sa, asb]);
                let r_zv = cp.refl(zv)?;
                let p_eq = cp.app2_eq(c_pr, fst_e, r_zv)?;
                let i_eq = cp.app_eq(c_inr, p_eq)?;
                cp.abs(15, sb, i_eq)?
            };
            let c_st = cp.arena_mut().mk_const(C_ITREE_STEP, vec![sb, q, p, qb]);
            let kb_fst = cp.app_eq(kb, fst_e)?;
            let st_kb = cp.app_eq(c_st, kb_fst)?;
            let sr_0 = cp.mk_comb(st_kb, snd_e)?;
            let sr_eq = cp.mk_comb(sr_0, r_pr)?;
            let c_map = cp.arena_mut().mk_const(C_STEP_RES_MAP_STATE, vec![sb, q, qb, st_ab]);
            let map_eq = cp.app2_eq(c_map, lift_eq, sr_eq)?;
            let lift_fn = {
                let a = cp.arena_mut();
                let zv = a.mk_fvar(15, sb);
                let pr_z = mk_pair(a, qa, sb, av_t, zv);
                let inr_z = mk_inr(a, sa, asb, pr_z);
                mk_lam(a, 15, sb, inr_z)
            };
            let res_eq = cp.trans_chain(&[a1, bt, sc_r, b_fr, map_eq])?;
            Ok((res_eq, lift_fn))
        };

        // Helper: `StepResMapState f (StepResMapState g sr) = StepResMapState (λx. f (g x)) sr`
        let prove_map_compose = |cp: &mut CombProof<'_>, t0: TypeId, t1: TypeId, t2: TypeId, f_tm: TermId, g_tm: TermId, sr0: TermId| -> Result<(Step, TermId), CombError> {
            let fg_tm = {
                let a = cp.arena_mut();
                let z = a.mk_fvar(88, t0);
                let gz = a.mk_app(g_tm, z);
                let fgz = a.mk_app(f_tm, gz);
                mk_lam(a, 88, t0, fgz)
            };
            let sr_cases = use_step_res_cases_for(cp, step_res_cases, t0, q, tc, sr0)?;
            let t_sr0 = ty_step_res(cp.arena_mut(), t0, q, tc);
            let fe = ty_fail_event(cp.arena_mut());
            let (rv, sv, qv, ev) = {
                let a = cp.arena_mut();
                (a.mk_fvar(80, tc), a.mk_fvar(81, t0), a.mk_fvar(82, q), a.mk_fvar(83, fe))
            };
            let (e_ret, e_req, e_tau, e_flt) = {
                let a = cp.arena_mut();
                let c_ret = a.mk_const(C_STEP_RET, vec![t0, q, tc]);
                let a_ret = a.mk_app(c_ret, rv);
                let c_req = a.mk_const(C_STEP_REQ, vec![t0, q, tc]);
                let a_req = mk_app2(a, c_req, sv, qv);
                let c_tau = a.mk_const(C_STEP_TAU, vec![t0, q, tc]);
                let a_tau = a.mk_app(c_tau, sv);
                let c_flt = a.mk_const(C_STEP_FAULT, vec![t0, q, tc]);
                let a_flt = a.mk_app(c_flt, ev);
                (
                    a.mk_eq_typed(t_sr0, sr0, a_ret),
                    a.mk_eq_typed(t_sr0, sr0, a_req),
                    a.mk_eq_typed(t_sr0, sr0, a_tau),
                    a.mk_eq_typed(t_sr0, sr0, a_flt),
                )
            };
            let ex_ret = mk_c_exists(cp.arena_mut(), 80, tc, e_ret);
            let ex_req_q = mk_c_exists(cp.arena_mut(), 82, q, e_req);
            let ex_req = mk_c_exists(cp.arena_mut(), 81, t0, ex_req_q);
            let ex_tau = mk_c_exists(cp.arena_mut(), 81, t0, e_tau);
            let ex_flt = mk_c_exists(cp.arena_mut(), 83, fe, e_flt);
            let d_tf = mk_c_or(cp.arena_mut(), ex_tau, ex_flt);
            let d_rtf = mk_c_or(cp.arena_mut(), ex_req, d_tf);

            let (mf, mg, mfg) = {
                let a = cp.arena_mut();
                let c_mf = a.mk_const(C_STEP_RES_MAP_STATE, vec![t1, q, tc, t2]);
                let mf = a.mk_app(c_mf, f_tm);
                let c_mg = a.mk_const(C_STEP_RES_MAP_STATE, vec![t0, q, tc, t1]);
                let mg = a.mk_app(c_mg, g_tm);
                let c_mfg = a.mk_const(C_STEP_RES_MAP_STATE, vec![t0, q, tc, t2]);
                let mfg = a.mk_app(c_mfg, fg_tm);
                (mf, mg, mfg)
            };

            let br_ret = {
                let h_ex = cp.assume(ex_ret);
                let h_e = cp.assume(e_ret);
                let mg_e = cp.app_eq(mg, h_e)?;
                let mg_red = use_step_res_map_state_lemma(cp, step_res_map_state_ret, 0, t0, q, tc, t1, g_tm, rv, None)?;
                let mg_t = cp.trans(mg_e, mg_red)?;
                let l1 = cp.app_eq(mf, mg_t)?;
                let l2 = use_step_res_map_state_lemma(cp, step_res_map_state_ret, 0, t1, q, tc, t2, f_tm, rv, None)?;
                let mfg_e = cp.app_eq(mfg, h_e)?;
                let mfg_red = use_step_res_map_state_lemma(cp, step_res_map_state_ret, 0, t0, q, tc, t2, fg_tm, rv, None)?;
                let r1 = cp.trans(mfg_e, mfg_red)?;
                let r1_s = cp.sym(r1)?;
                let eq = cp.trans_chain(&[l1, l2, r1_s])?;
                cp.exists_elim(l, h_ex, 80, tc, eq)?
            };
            let br_req = {
                let h_ex_s = cp.assume(ex_req);
                let h_ex_q = cp.assume(ex_req_q);
                let h_e = cp.assume(e_req);
                let gsv = cp.arena_mut().mk_app(g_tm, sv);
                let mg_e = cp.app_eq(mg, h_e)?;
                let mg_red = use_step_res_map_state_lemma(cp, step_res_map_state_req, 1, t0, q, tc, t1, g_tm, sv, Some(qv))?;
                let mg_t = cp.trans(mg_e, mg_red)?;
                let l1 = cp.app_eq(mf, mg_t)?;
                let l2 = use_step_res_map_state_lemma(cp, step_res_map_state_req, 1, t1, q, tc, t2, f_tm, gsv, Some(qv))?;
                let mfg_e = cp.app_eq(mfg, h_e)?;
                let mfg_red = use_step_res_map_state_lemma(cp, step_res_map_state_req, 1, t0, q, tc, t2, fg_tm, sv, Some(qv))?;
                let r1 = cp.trans(mfg_e, mfg_red)?;
                let b_fg = cp.beta(fg_tm, sv)?;
                let c_rq = cp.arena_mut().mk_const(C_STEP_REQ, vec![t2, q, tc]);
                let r_qv = cp.refl(qv)?;
                let r2 = cp.app2_eq(c_rq, b_fg, r_qv)?;
                let r12 = cp.trans(r1, r2)?;
                let r12_s = cp.sym(r12)?;
                let eq = cp.trans_chain(&[l1, l2, r12_s])?;
                let g_q = cp.exists_elim(l, h_ex_q, 82, q, eq)?;
                cp.exists_elim(l, h_ex_s, 81, t0, g_q)?
            };
            let br_tau = {
                let h_ex = cp.assume(ex_tau);
                let h_e = cp.assume(e_tau);
                let gsv = cp.arena_mut().mk_app(g_tm, sv);
                let mg_e = cp.app_eq(mg, h_e)?;
                let mg_red = use_step_res_map_state_lemma(cp, step_res_map_state_tau, 2, t0, q, tc, t1, g_tm, sv, None)?;
                let mg_t = cp.trans(mg_e, mg_red)?;
                let l1 = cp.app_eq(mf, mg_t)?;
                let l2 = use_step_res_map_state_lemma(cp, step_res_map_state_tau, 2, t1, q, tc, t2, f_tm, gsv, None)?;
                let mfg_e = cp.app_eq(mfg, h_e)?;
                let mfg_red = use_step_res_map_state_lemma(cp, step_res_map_state_tau, 2, t0, q, tc, t2, fg_tm, sv, None)?;
                let r1 = cp.trans(mfg_e, mfg_red)?;
                let b_fg = cp.beta(fg_tm, sv)?;
                let c_t = cp.arena_mut().mk_const(C_STEP_TAU, vec![t2, q, tc]);
                let r2 = cp.app_eq(c_t, b_fg)?;
                let r12 = cp.trans(r1, r2)?;
                let r12_s = cp.sym(r12)?;
                let eq = cp.trans_chain(&[l1, l2, r12_s])?;
                cp.exists_elim(l, h_ex, 81, t0, eq)?
            };
            let br_flt = {
                let h_ex = cp.assume(ex_flt);
                let h_e = cp.assume(e_flt);
                let mg_e = cp.app_eq(mg, h_e)?;
                let mg_red = use_step_res_map_state_lemma(cp, step_res_map_state_fault, 3, t0, q, tc, t1, g_tm, ev, None)?;
                let mg_t = cp.trans(mg_e, mg_red)?;
                let l1 = cp.app_eq(mf, mg_t)?;
                let l2 = use_step_res_map_state_lemma(cp, step_res_map_state_fault, 3, t1, q, tc, t2, f_tm, ev, None)?;
                let mfg_e = cp.app_eq(mfg, h_e)?;
                let mfg_red = use_step_res_map_state_lemma(cp, step_res_map_state_fault, 3, t0, q, tc, t2, fg_tm, ev, None)?;
                let r1 = cp.trans(mfg_e, mfg_red)?;
                let r1_s = cp.sym(r1)?;
                let eq = cp.trans_chain(&[l1, l2, r1_s])?;
                cp.exists_elim(l, h_ex, 83, fe, eq)?
            };
            let a_dtf = cp.assume(d_tf);
            let o1 = or_elim_disch(cp, l, a_dtf, ex_tau, br_tau, ex_flt, br_flt)?;
            let a_drtf = cp.assume(d_rtf);
            let o2 = or_elim_disch(cp, l, a_drtf, ex_req, br_req, d_tf, o1)?;
            let eq = or_elim_disch(cp, l, sr_cases, ex_ret, br_ret, d_rtf, o2)?;
            Ok((eq, fg_tm))
        };

        // Now prove both directions (`forward = true` and `forward = false`)!
        let prove_dir = |cp: &mut CombProof<'_>, forward: bool| -> Result<Step, CombError> {
            let b = cp.arena().ty_bool();
            let fe = ty_fail_event(cp.arena_mut());
            let (sa, sb, ma, mb, rel) = if forward {
                (st_l, st_r, lhs_m, rhs_m, r_fwd)
            } else {
                (st_r, st_l, rhs_m, lhs_m, r_bwd)
            };
            let u_fs = use_itree_fwd_sim_unfold(cp, itree_fwd_sim_unfold, sa, sb, q, p, tc, rel, ma, mb)?;
            let (lhs_init_tm, rhs_init_tm, m_init) = {
                let a = cp.arena_mut();
                let c_in_l = a.mk_const(C_ITREE_INIT, vec![st_l, q, p, tc]);
                let c_in_r = a.mk_const(C_ITREE_INIT, vec![st_r, q, p, tc]);
                let c_in_m = a.mk_const(C_ITREE_INIT, vec![s1, q, p, ta]);
                (a.mk_app(c_in_l, lhs_m), a.mk_app(c_in_r, rhs_m), a.mk_app(c_in_m, m))
            };
            let init_ok = intro_r1(cp, forward, lhs_init_tm, rhs_init_tm, m_init, init_l_eq, in_r)?;

            let (sl, sr) = if forward {
                let a = cp.arena_mut();
                (a.mk_fvar(10, st_l), a.mk_fvar(11, st_r))
            } else {
                let a = cp.arena_mut();
                (a.mk_fvar(11, st_l), a.mk_fvar(10, st_r))
            };
            let prep = cp.arena_mut().mk_fvar(12, opt_p);
            let r_hyp_tm = if forward {
                mk_app2(cp.arena_mut(), rel, sl, sr)
            } else {
                mk_app2(cp.arena_mut(), rel, sr, sl)
            };
            let h_r_raw = cp.assume(r_hyp_tm);
            let b_r = if forward {
                cp.beta_reduce_n(rel, &[sl, sr])?
            } else {
                cp.beta_reduce_n(rel, &[sr, sl])?
            };
            let h_or_all = cp.eq_mp(b_r, h_r_raw)?;
            let (c1_tm, d23_tm) = dest_or_term(cp.arena(), h_or_all.concl)?;
            let (c2_tm, c3_tm) = dest_or_term(cp.arena(), d23_tm)?;

            let (rc_l_m, rc_r_m, st_l_m, st_r_m, rec_sl, rec_sr, sr_l_tm, sr_r_tm) = {
                let a = cp.arena_mut();
                let c_rc_l = a.mk_const(C_ITREE_RECOVER, vec![st_l, q, p, tc]);
                let c_rc_r = a.mk_const(C_ITREE_RECOVER, vec![st_r, q, p, tc]);
                let c_st_l = a.mk_const(C_ITREE_STEP, vec![st_l, q, p, tc]);
                let c_st_r = a.mk_const(C_ITREE_STEP, vec![st_r, q, p, tc]);
                let rc_l_m = a.mk_app(c_rc_l, lhs_m);
                let rc_r_m = a.mk_app(c_rc_r, rhs_m);
                let st_l_m = a.mk_app(c_st_l, lhs_m);
                let st_r_m = a.mk_app(c_st_r, rhs_m);
                let rec_sl = a.mk_app(rc_l_m, sl);
                let rec_sr = a.mk_app(rc_r_m, sr);
                let sr_l_tm = mk_app2(a, st_l_m, sl, prep);
                let sr_r_tm = mk_app2(a, st_r_m, sr, prep);
                (rc_l_m, rc_r_m, st_l_m, st_r_m, rec_sl, rec_sr, sr_l_tm, sr_r_tm)
            };
            let r_pr = cp.refl(prep)?;

            // Helper: prove step match when BOTH sides reduce to `StepResMapState f_l (step (k2 bv) x3 prep)` & `StepResMapState f_r (step (k2 bv) x3 prep)`!
            let finish_k2_step = |cp: &mut CombProof<'_>, av_t: TermId, bv_t: TermId, x3_t: TermId, eq_sl_map: Step, fl_t: TermId, eq_sr_map: Step, fr_t: TermId, lift_r_a: TermId, g_23: TermId| -> Result<Step, CombError> {
                let src_sr = {
                    let a = cp.arena_mut();
                    let k2b = a.mk_app(k2, bv_t);
                    let c_st3 = a.mk_const(C_ITREE_STEP, vec![s3, q, p, tc]);
                    let st3_k2b = a.mk_app(c_st3, k2b);
                    mk_app2(a, st3_k2b, x3_t, prep)
                };
                let (sr1, sr2, eq1, eq2, f1, f2) = if forward {
                    (sr_l_tm, sr_r_tm, eq_sl_map, eq_sr_map, Some(fl_t), Some(fr_t))
                } else {
                    (sr_r_tm, sr_l_tm, eq_sr_map, eq_sl_map, Some(fr_t), Some(fl_t))
                };
                prove_mapped_step_match(
                    cp, l, step_res_case_ret, step_res_case_req, step_res_case_tau, step_res_case_fault,
                    step_res_cases, step_res_map_state_ret, step_res_map_state_req, step_res_map_state_tau,
                    step_res_map_state_fault, s3, sa, sb, q, tc, rel, src_sr, sr1, sr2, eq1, eq2, f1, f2,
                    |cp, sv| {
                        let bl = cp.beta(fl_t, sv)?;
                        let (fl_sv, fr_sv, inr_bv_sv) = {
                            let a = cp.arena_mut();
                            let fl_sv = a.mk_app(fl_t, sv);
                            let fr_sv = a.mk_app(fr_t, sv);
                            let pr = mk_pair(a, tb, s3, bv_t, sv);
                            let inr_bv_sv = mk_inr(a, s2, b_s3, pr);
                            (fl_sv, fr_sv, inr_bv_sv)
                        };
                        let b1 = cp.beta(fr_t, sv)?;
                        let b2 = cp.beta(g_23, sv)?;
                        let b3 = cp.app_eq(lift_r_a, b2)?;
                        let b4 = cp.beta(lift_r_a, inr_bv_sv)?;
                        let br_norm = cp.trans_chain(&[b1, b3, b4])?;
                        intro_r3(cp, forward, fl_sv, fr_sv, av_t, bv_t, sv, bl, br_norm)
                    },
                )
            };

            // Helper: prove step match when BOTH sides reduce to `StepResCase (step (k1 av) x2 prep) ...`!
            // Specifically:
            //   sr_l_tm = StepResCase (StepResMapState lift12 (step (k1 av) x2 prep)) on_l_ret on_l_req on_l_tau on_l_flt
            //   sr_r_tm = StepResMapState lift_r_a (StepResCase (step (k1 av) x2 prep) on_23_ret on_23_req on_23_tau on_23_flt)
            let finish_k1_step = |cp: &mut CombProof<'_>, av_t: TermId, x2_t: TermId, eq_l_sc: Step, eq_r_sc: Step, lift_r_a: TermId| -> Result<Step, CombError> {
                let k1_sr = {
                    let a = cp.arena_mut();
                    let k1a = a.mk_app(k1, av_t);
                    let c_st2 = a.mk_const(C_ITREE_STEP, vec![s2, q, p, tb]);
                    let st2_k1a = a.mk_app(c_st2, k1a);
                    mk_app2(a, st2_k1a, x2_t, prep)
                };
                let sr_cases = use_step_res_cases_for(cp, step_res_cases, s2, q, tb, k1_sr)?;
                let t_sr2 = ty_step_res(cp.arena_mut(), s2, q, tb);
                let (bv_c, s2_c, q2_c, ev2_c) = {
                    let a = cp.arena_mut();
                    (a.mk_fvar(74, tb), a.mk_fvar(75, s2), a.mk_fvar(76, q), a.mk_fvar(77, fe))
                };
                let (e_ret, e_req, e_tau, e_flt) = {
                    let a = cp.arena_mut();
                    let c_ret = a.mk_const(C_STEP_RET, vec![s2, q, tb]);
                    let a_ret = a.mk_app(c_ret, bv_c);
                    let c_req = a.mk_const(C_STEP_REQ, vec![s2, q, tb]);
                    let a_req = mk_app2(a, c_req, s2_c, q2_c);
                    let c_tau = a.mk_const(C_STEP_TAU, vec![s2, q, tb]);
                    let a_tau = a.mk_app(c_tau, s2_c);
                    let c_flt = a.mk_const(C_STEP_FAULT, vec![s2, q, tb]);
                    let a_flt = a.mk_app(c_flt, ev2_c);
                    (
                        a.mk_eq_typed(t_sr2, k1_sr, a_ret),
                        a.mk_eq_typed(t_sr2, k1_sr, a_req),
                        a.mk_eq_typed(t_sr2, k1_sr, a_tau),
                        a.mk_eq_typed(t_sr2, k1_sr, a_flt),
                    )
                };
                let ex_ret = mk_c_exists(cp.arena_mut(), 74, tb, e_ret);
                let ex_req_q = mk_c_exists(cp.arena_mut(), 76, q, e_req);
                let ex_req = mk_c_exists(cp.arena_mut(), 75, s2, ex_req_q);
                let ex_tau = mk_c_exists(cp.arena_mut(), 75, s2, e_tau);
                let ex_flt = mk_c_exists(cp.arena_mut(), 77, fe, e_flt);
                let d_tf = mk_c_or(cp.arena_mut(), ex_tau, ex_flt);
                let d_rtf = mk_c_or(cp.arena_mut(), ex_req, d_tf);

                // Extract branches from RHS of eq_l_sc and eq_r_sc
                let l_rhs = match cp.arena().terms.get(eq_l_sc.concl)?.clone() {
                    holw_core::hol::TermKind::App(_, rhs) => rhs,
                    _ => return Err(CombError::Rule("expected eq in eq_l_sc")),
                };
                let (l_fr, l_fq, l_ft, l_ff) = extract_step_res_case_branches(cp.arena(), l_rhs)?;
                let r_rhs = match cp.arena().terms.get(eq_r_sc.concl)?.clone() {
                    holw_core::hol::TermKind::App(_, rhs) => rhs,
                    _ => return Err(CombError::Rule("expected eq in eq_r_sc")),
                };
                let r_inner_sc = match cp.arena().terms.get(r_rhs)?.clone() {
                    holw_core::hol::TermKind::App(_, arg) => arg,
                    _ => return Err(CombError::Rule("expected map app in eq_r_sc")),
                };
                let (r_fr, r_fq, r_ft, r_ff) = extract_step_res_case_branches(cp.arena(), r_inner_sc)?;

                let (lift12_a, map12_app, map_r_app, sres_l, sres_23, c_sc_l, c_sc_r) = {
                    let a = cp.arena_mut();
                    let zv = a.mk_fvar(15, s2);
                    let pr_az = mk_pair(a, ta, s2, av_t, zv);
                    let inr_az = mk_inr(a, s1, a_s2, pr_az);
                    let lift12_a = mk_lam(a, 15, s2, inr_az);
                    let c_m12 = a.mk_const(C_STEP_RES_MAP_STATE, vec![s2, q, tb, st12]);
                    let map12_app = a.mk_app(c_m12, lift12_a);
                    let c_mr = a.mk_const(C_STEP_RES_MAP_STATE, vec![st23, q, tc, st_r]);
                    let map_r_app = a.mk_app(c_mr, lift_r_a);
                    let sres_l = ty_step_res(a, st_l, q, tc);
                    let sres_23 = ty_step_res(a, st23, q, tc);
                    let c_sc_l = a.mk_const(C_STEP_RES_CASE, vec![st12, q, tb, sres_l]);
                    let c_sc_r = a.mk_const(C_STEP_RES_CASE, vec![s2, q, tb, sres_23]);
                    (lift12_a, map12_app, map_r_app, sres_l, sres_23, c_sc_l, c_sc_r)
                };

                let (sim_on_ret, sim_on_req, sim_on_tau, sim_on_flt) =
                    build_fwd_sim_step_branches(cp.arena_mut(), sa, sb, q, tc, rel, if forward { sr_r_tm } else { sr_l_tm });
                let rw_sim_lhs = |cp: &mut CombProof<'_>, eq_s: Step| -> Result<Step, CombError> {
                    let ctx = {
                        let a = cp.arena_mut();
                        let t_sa = ty_step_res(a, sa, q, tc);
                        let v = a.mk_fvar(95, t_sa);
                        let cc = a.mk_const(C_STEP_RES_CASE, vec![sa, q, tc, b]);
                        let body = mk_app_many(a, cc, &[v, sim_on_ret, sim_on_req, sim_on_tau, sim_on_flt]);
                        mk_lam(a, 95, t_sa, body)
                    };
                    cp.rewrite_ctx(ctx, eq_s)
                };
                let r_l_fr = cp.refl(l_fr)?;
                let r_l_fq = cp.refl(l_fq)?;
                let r_l_ft = cp.refl(l_ft)?;
                let r_l_ff = cp.refl(l_ff)?;
                let r_r_fr = cp.refl(r_fr)?;
                let r_r_fq = cp.refl(r_fq)?;
                let r_r_ft = cp.refl(r_ft)?;
                let r_r_ff = cp.refl(r_ff)?;

                // Case k1 -> StepRet bv_c => delegate to finish_k2_step!
                let br_ret = {
                    let h_ex = cp.assume(ex_ret);
                    let h_e = cp.assume(e_ret);
                    let m12_0 = cp.app_eq(map12_app, h_e)?;
                    let m12_1 = use_step_res_map_state_lemma(cp, step_res_map_state_ret, 0, s2, q, tb, st12, lift12_a, bv_c, None)?;
                    let m12 = cp.trans(m12_0, m12_1)?;
                    let l_rw = cp.app_many_eq(c_sc_l, &[m12, r_l_fr, r_l_fq, r_l_ft, r_l_ff])?;
                    let l_red = use_step_res_case_ret(cp, step_res_case_ret, st12, q, tb, sres_l, bv_c, l_fr, l_fq, l_ft, l_ff)?;
                    let l_bt = cp.beta(l_fr, bv_c)?;
                    let eq_l_k2 = cp.trans_chain(&[eq_l_sc, l_rw, l_red, l_bt])?;

                    let r_rw = cp.app_many_eq(c_sc_r, &[h_e, r_r_fr, r_r_fq, r_r_ft, r_r_ff])?;
                    let r_red = use_step_res_case_ret(cp, step_res_case_ret, s2, q, tb, sres_23, bv_c, r_fr, r_fq, r_ft, r_ff)?;
                    let r_bt = cp.beta(r_fr, bv_c)?;
                    let r_inner = cp.trans_chain(&[r_rw, r_red, r_bt])?;
                    let mr_inner = cp.app_eq(map_r_app, r_inner)?;
                    let eq_r_k2_0 = cp.trans(eq_r_sc, mr_inner)?;

                    let (fl_t, g_23, k2b_in, k2b_sr) = {
                        let a = cp.arena_mut();
                        let zv = a.mk_fvar(15, s3);
                        let pr_bz = mk_pair(a, tb, s3, bv_c, zv);
                        let inr_l = mk_inr(a, st12, b_s3, pr_bz);
                        let fl_t = mk_lam(a, 15, s3, inr_l);
                        let inr_23 = mk_inr(a, s2, b_s3, pr_bz);
                        let g_23 = mk_lam(a, 15, s3, inr_23);
                        let k2b = a.mk_app(k2, bv_c);
                        let c_in3 = a.mk_const(C_ITREE_INIT, vec![s3, q, p, tc]);
                        let k2b_in = a.mk_app(c_in3, k2b);
                        let c_st3 = a.mk_const(C_ITREE_STEP, vec![s3, q, p, tc]);
                        let st3_k2b = a.mk_app(c_st3, k2b);
                        let k2b_sr = mk_app2(a, st3_k2b, k2b_in, prep);
                        (fl_t, g_23, k2b_in, k2b_sr)
                    };
                    let (comp_eq, fr_t) = prove_map_compose(cp, s3, st23, st_r, lift_r_a, g_23, k2b_sr)?;
                    let eq_r_k2 = cp.trans(eq_r_k2_0, comp_eq)?;
                    let g = finish_k2_step(cp, av_t, bv_c, k2b_in, eq_l_k2, fl_t, eq_r_k2, fr_t, lift_r_a, g_23)?;
                    cp.exists_elim(l, h_ex, 74, tb, g)?
                };

                // Case k1 -> StepReq s2_c q2_c
                let br_req = {
                    let h_ex_s = cp.assume(ex_req);
                    let h_ex_q = cp.assume(ex_req_q);
                    let h_e = cp.assume(e_req);
                    let m12_0 = cp.app_eq(map12_app, h_e)?;
                    let m12_1 = use_step_res_map_state_lemma(cp, step_res_map_state_req, 1, s2, q, tb, st12, lift12_a, s2_c, Some(q2_c))?;
                    let m12 = cp.trans(m12_0, m12_1)?;
                    let l_rw = cp.app_many_eq(c_sc_l, &[m12, r_l_fr, r_l_fq, r_l_ft, r_l_ff])?;
                    let l12_s2 = cp.arena_mut().mk_app(lift12_a, s2_c);
                    let l_red = use_step_res_case_req(cp, step_res_case_req, st12, q, tb, sres_l, l12_s2, q2_c, l_fr, l_fq, l_ft, l_ff)?;
                    let l_bt = cp.beta_reduce_n(l_fq, &[l12_s2, q2_c])?;
                    let eq_l_s = cp.trans_chain(&[eq_l_sc, l_rw, l_red, l_bt])?;

                    let r_rw = cp.app_many_eq(c_sc_r, &[h_e, r_r_fr, r_r_fq, r_r_ft, r_r_ff])?;
                    let r_red = use_step_res_case_req(cp, step_res_case_req, s2, q, tb, sres_23, s2_c, q2_c, r_fr, r_fq, r_ft, r_ff)?;
                    let r_bt = cp.beta_reduce_n(r_fq, &[s2_c, q2_c])?;
                    let r_inner = cp.trans_chain(&[r_rw, r_red, r_bt])?;
                    let mr_inner = cp.app_eq(map_r_app, r_inner)?;
                    let inl_s2 = mk_inl(cp.arena_mut(), s2, b_s3, s2_c);
                    let r_map = use_step_res_map_state_lemma(cp, step_res_map_state_req, 1, st23, q, tc, st_r, lift_r_a, inl_s2, Some(q2_c))?;
                    let eq_r_s = cp.trans_chain(&[eq_r_sc, mr_inner, r_map])?;

                    let sl_n = mk_inl(cp.arena_mut(), st12, b_s3, l12_s2);
                    let sr_n = cp.arena_mut().mk_app(lift_r_a, inl_s2);
                    let b_l12 = cp.beta(lift12_a, s2_c)?;
                    let eq_sl_n = cp.app_eq(inl_st12_c, b_l12)?;
                    let eq_sr_n = cp.beta(lift_r_a, inl_s2)?;
                    let r_n = intro_r2(cp, forward, sl_n, sr_n, av_t, s2_c, eq_sl_n, eq_sr_n)?;
                    let (eq1, eq2, x1_n, x2_n) = if forward {
                        (eq_l_s, eq_r_s, sl_n, sr_n)
                    } else {
                        (eq_r_s, eq_l_s, sr_n, sl_n)
                    };
                    let cj = cp.conj(l, eq2, r_n)?;
                    let pred_ex = {
                        let a = cp.arena_mut();
                        let sr2_t = if forward { sr_r_tm } else { sr_l_tm };
                        let sr2_ty = ty_step_res(a, sb, q, tc);
                        let z2 = a.mk_fvar(23, sb);
                        let c_rq = a.mk_const(C_STEP_REQ, vec![sb, q, tc]);
                        let a_rq = mk_app2(a, c_rq, z2, q2_c);
                        let e_sr2 = a.mk_eq_typed(sr2_ty, sr2_t, a_rq);
                        let r_app = mk_app2(a, rel, x1_n, z2);
                        let body = mk_c_and(a, e_sr2, r_app);
                        mk_lam(a, 23, sb, body)
                    };
                    let ex_w = cp.exists_intro(l, sb, pred_ex, x2_n, cj)?;
                    let rw = rw_sim_lhs(cp, eq1)?;
                    let red = use_step_res_case_req(cp, step_res_case_req, sa, q, tc, b, x1_n, q2_c, sim_on_ret, sim_on_req, sim_on_tau, sim_on_flt)?;
                    let bt = cp.beta_reduce_n(sim_on_req, &[x1_n, q2_c])?;
                    let tr = cp.trans_chain(&[rw, red, bt])?;
                    let g = cp.eq_mp_rev(tr, ex_w)?;
                    let g_q = cp.exists_elim(l, h_ex_q, 76, q, g)?;
                    cp.exists_elim(l, h_ex_s, 75, s2, g_q)?
                };

                // Case k1 -> StepTau s2_c
                let br_tau = {
                    let h_ex = cp.assume(ex_tau);
                    let h_e = cp.assume(e_tau);
                    let m12_0 = cp.app_eq(map12_app, h_e)?;
                    let m12_1 = use_step_res_map_state_lemma(cp, step_res_map_state_tau, 2, s2, q, tb, st12, lift12_a, s2_c, None)?;
                    let m12 = cp.trans(m12_0, m12_1)?;
                    let l_rw = cp.app_many_eq(c_sc_l, &[m12, r_l_fr, r_l_fq, r_l_ft, r_l_ff])?;
                    let l12_s2 = cp.arena_mut().mk_app(lift12_a, s2_c);
                    let l_red = use_step_res_case_tau(cp, step_res_case_tau, st12, q, tb, sres_l, l12_s2, l_fr, l_fq, l_ft, l_ff)?;
                    let l_bt = cp.beta(l_ft, l12_s2)?;
                    let eq_l_s = cp.trans_chain(&[eq_l_sc, l_rw, l_red, l_bt])?;

                    let r_rw = cp.app_many_eq(c_sc_r, &[h_e, r_r_fr, r_r_fq, r_r_ft, r_r_ff])?;
                    let r_red = use_step_res_case_tau(cp, step_res_case_tau, s2, q, tb, sres_23, s2_c, r_fr, r_fq, r_ft, r_ff)?;
                    let r_bt = cp.beta(r_ft, s2_c)?;
                    let r_inner = cp.trans_chain(&[r_rw, r_red, r_bt])?;
                    let mr_inner = cp.app_eq(map_r_app, r_inner)?;
                    let inl_s2 = mk_inl(cp.arena_mut(), s2, b_s3, s2_c);
                    let r_map = use_step_res_map_state_lemma(cp, step_res_map_state_tau, 2, st23, q, tc, st_r, lift_r_a, inl_s2, None)?;
                    let eq_r_s = cp.trans_chain(&[eq_r_sc, mr_inner, r_map])?;

                    let sl_n = mk_inl(cp.arena_mut(), st12, b_s3, l12_s2);
                    let sr_n = cp.arena_mut().mk_app(lift_r_a, inl_s2);
                    let b_l12 = cp.beta(lift12_a, s2_c)?;
                    let eq_sl_n = cp.app_eq(inl_st12_c, b_l12)?;
                    let eq_sr_n = cp.beta(lift_r_a, inl_s2)?;
                    let r_n = intro_r2(cp, forward, sl_n, sr_n, av_t, s2_c, eq_sl_n, eq_sr_n)?;
                    let (eq1, eq2, x1_n, x2_n) = if forward {
                        (eq_l_s, eq_r_s, sl_n, sr_n)
                    } else {
                        (eq_r_s, eq_l_s, sr_n, sl_n)
                    };
                    let cj = cp.conj(l, eq2, r_n)?;
                    let pred_ex = {
                        let a = cp.arena_mut();
                        let sr2_t = if forward { sr_r_tm } else { sr_l_tm };
                        let sr2_ty = ty_step_res(a, sb, q, tc);
                        let z2 = a.mk_fvar(23, sb);
                        let c_t = a.mk_const(C_STEP_TAU, vec![sb, q, tc]);
                        let a_t = a.mk_app(c_t, z2);
                        let e_sr2 = a.mk_eq_typed(sr2_ty, sr2_t, a_t);
                        let r_app = mk_app2(a, rel, x1_n, z2);
                        let body = mk_c_and(a, e_sr2, r_app);
                        mk_lam(a, 23, sb, body)
                    };
                    let ex_w = cp.exists_intro(l, sb, pred_ex, x2_n, cj)?;
                    let rw = rw_sim_lhs(cp, eq1)?;
                    let red = use_step_res_case_tau(cp, step_res_case_tau, sa, q, tc, b, x1_n, sim_on_ret, sim_on_req, sim_on_tau, sim_on_flt)?;
                    let bt = cp.beta(sim_on_tau, x1_n)?;
                    let tr = cp.trans_chain(&[rw, red, bt])?;
                    let g = cp.eq_mp_rev(tr, ex_w)?;
                    cp.exists_elim(l, h_ex, 75, s2, g)?
                };

                // Case k1 -> StepFault ev2_c
                let br_flt = {
                    let h_ex = cp.assume(ex_flt);
                    let h_e = cp.assume(e_flt);
                    let m12_0 = cp.app_eq(map12_app, h_e)?;
                    let m12_1 = use_step_res_map_state_lemma(cp, step_res_map_state_fault, 3, s2, q, tb, st12, lift12_a, ev2_c, None)?;
                    let m12 = cp.trans(m12_0, m12_1)?;
                    let l_rw = cp.app_many_eq(c_sc_l, &[m12, r_l_fr, r_l_fq, r_l_ft, r_l_ff])?;
                    let l_red = use_step_res_case_fault(cp, step_res_case_fault, st12, q, tb, sres_l, ev2_c, l_fr, l_fq, l_ft, l_ff)?;
                    let eq_l_s = cp.trans_chain(&[eq_l_sc, l_rw, l_red])?;

                    let r_rw = cp.app_many_eq(c_sc_r, &[h_e, r_r_fr, r_r_fq, r_r_ft, r_r_ff])?;
                    let r_red = use_step_res_case_fault(cp, step_res_case_fault, s2, q, tb, sres_23, ev2_c, r_fr, r_fq, r_ft, r_ff)?;
                    let r_inner = cp.trans(r_rw, r_red)?;
                    let mr_inner = cp.app_eq(map_r_app, r_inner)?;
                    let r_map = use_step_res_map_state_lemma(cp, step_res_map_state_fault, 3, st23, q, tc, st_r, lift_r_a, ev2_c, None)?;
                    let eq_r_s = cp.trans_chain(&[eq_r_sc, mr_inner, r_map])?;

                    let (eq1, eq2) = if forward { (eq_l_s, eq_r_s) } else { (eq_r_s, eq_l_s) };
                    let rw = rw_sim_lhs(cp, eq1)?;
                    let red = use_step_res_case_fault(cp, step_res_case_fault, sa, q, tc, b, ev2_c, sim_on_ret, sim_on_req, sim_on_tau, sim_on_flt)?;
                    let bt = cp.beta(sim_on_flt, ev2_c)?;
                    let tr = cp.trans_chain(&[rw, red, bt])?;
                    let g = cp.eq_mp_rev(tr, eq2)?;
                    cp.exists_elim(l, h_ex, 77, fe, g)?
                };

                let a_dtf = cp.assume(d_tf);
                let o1 = or_elim_disch(cp, l, a_dtf, ex_tau, br_tau, ex_flt, br_flt)?;
                let a_drtf = cp.assume(d_rtf);
                let o2 = or_elim_disch(cp, l, a_drtf, ex_req, br_req, d_tf, o1)?;
                or_elim_disch(cp, l, sr_cases, ex_ret, br_ret, d_rtf, o2)
            };

            // ---- Branch 1: sl = Inl (Inl x1) ∧ sr = Inl x1 ----
            let br_1 = {
                let h_ex = cp.assume(c1_tm);
                let x1 = cp.arena_mut().mk_fvar(60, s1);
                let (inl_x1, conj1_tm) = {
                    let a = cp.arena_mut();
                    let inl_x1 = mk_inl(a, s1, a_s2, x1);
                    let l1 = mk_inl(a, st12, b_s3, inl_x1);
                    let r1 = mk_inl(a, s1, a_st23, x1);
                    let e1 = a.mk_eq_typed(st_l, sl, l1);
                    let e2 = a.mk_eq_typed(st_r, sr, r1);
                    (inl_x1, mk_c_and(a, e1, e2))
                };
                let h_c1 = cp.assume(conj1_tm);
                let eq_sl = cp.conj_l(l, h_c1)?;
                let eq_sr = cp.conj_r(l, h_c1)?;

                // recover
                let rc_l0 = cp.app_eq(rc_l_m, eq_sl)?;
                let rc_l1 = red_rec_inl(cp, st12, b_s3, st_l, rc_l, rc_fn_l, inl_x1)?;
                let rc_12_i = red_rec_inl(cp, s1, a_s2, st12, rc_12, rc_fn_12, x1)?;
                let rc_l2 = cp.app_eq(inl_st12_c, rc_12_i)?;
                let eq_rec_l = cp.trans_chain(&[rc_l0, rc_l1, rc_l2])?;
                let rc_r0 = cp.app_eq(rc_r_m, eq_sr)?;
                let rc_r1 = red_rec_inl(cp, s1, a_st23, st_r, rc_r, rc_fn_r, x1)?;
                let eq_rec_r = cp.trans(rc_r0, rc_r1)?;
                let rec_x1 = {
                    let a = cp.arena_mut();
                    let c_rc1 = a.mk_const(C_ITREE_RECOVER, vec![s1, q, p, ta]);
                    let rc1_m = a.mk_app(c_rc1, m);
                    a.mk_app(rc1_m, x1)
                };
                let rec_ok = intro_r1(cp, forward, rec_sl, rec_sr, rec_x1, eq_rec_l, eq_rec_r)?;

                // step: case split `step m x1 prep`
                let a_st_l = cp.app_eq(st_l_m, eq_sl)?;
                let c_st_l_eq = cp.mk_comb(a_st_l, r_pr)?;
                let red_st_l = red_step_inl(cp, st12, b_s3, st_l, tc, st_l_eq, st_fn_l, inl_x1, prep)?;
                let eq_sl_0 = cp.trans(c_st_l_eq, red_st_l)?;
                let eq_m12_s = red_step_inl(cp, s1, a_s2, st12, tb, st_12, st_fn_12, x1, prep)?;
                let l_rhs0 = match cp.arena().terms.get(eq_sl_0.concl)?.clone() {
                    holw_core::hol::TermKind::App(_, rhs) => rhs,
                    _ => return Err(CombError::Rule("expected eq")),
                };
                let (l_fr, l_fq, l_ft, l_ff) = extract_step_res_case_branches(cp.arena(), l_rhs0)?;
                let sres_l = ty_step_res(cp.arena_mut(), st_l, q, tc);
                let c_sc_l = cp.arena_mut().mk_const(C_STEP_RES_CASE, vec![st12, q, tb, sres_l]);
                let r_l_fr = cp.refl(l_fr)?;
                let r_l_fq = cp.refl(l_fq)?;
                let r_l_ft = cp.refl(l_ft)?;
                let r_l_ff = cp.refl(l_ff)?;
                let sc_l_rw = cp.app_many_eq(c_sc_l, &[eq_m12_s, r_l_fr, r_l_fq, r_l_ft, r_l_ff])?;
                let eq_sl_1 = cp.trans(eq_sl_0, sc_l_rw)?;

                let a_st_r = cp.app_eq(st_r_m, eq_sr)?;
                let c_st_r_eq = cp.mk_comb(a_st_r, r_pr)?;
                let red_st_r = red_step_inl(cp, s1, a_st23, st_r, tc, st_r_eq, st_fn_r, x1, prep)?;
                let eq_sr_1 = cp.trans(c_st_r_eq, red_st_r)?;
                let r_rhs1 = match cp.arena().terms.get(eq_sr_1.concl)?.clone() {
                    holw_core::hol::TermKind::App(_, rhs) => rhs,
                    _ => return Err(CombError::Rule("expected eq")),
                };
                let (r_fr, r_fq, r_ft, r_ff) = extract_step_res_case_branches(cp.arena(), r_rhs1)?;

                let m12_rhs = match cp.arena().terms.get(eq_m12_s.concl)?.clone() {
                    holw_core::hol::TermKind::App(_, rhs) => rhs,
                    _ => return Err(CombError::Rule("expected eq")),
                };
                let (m12_fr, m12_fq, m12_ft, m12_ff) = extract_step_res_case_branches(cp.arena(), m12_rhs)?;
                let (sres_12, sres_r, c_sc_12, c_sc_r, m_sr) = {
                    let a = cp.arena_mut();
                    let sres_12 = ty_step_res(a, st12, q, tb);
                    let sres_r = ty_step_res(a, st_r, q, tc);
                    let c_sc_12 = a.mk_const(C_STEP_RES_CASE, vec![s1, q, ta, sres_12]);
                    let c_sc_r = a.mk_const(C_STEP_RES_CASE, vec![s1, q, ta, sres_r]);
                    let c_st1 = a.mk_const(C_ITREE_STEP, vec![s1, q, p, ta]);
                    let st1_m = a.mk_app(c_st1, m);
                    let m_sr = mk_app2(a, st1_m, x1, prep);
                    (sres_12, sres_r, c_sc_12, c_sc_r, m_sr)
                };
                let m_cases = use_step_res_cases_for(cp, step_res_cases, s1, q, ta, m_sr)?;
                let t_sr1 = ty_step_res(cp.arena_mut(), s1, q, ta);
                let (av_c, s1_c, q1_c, ev1_c) = {
                    let a = cp.arena_mut();
                    (a.mk_fvar(65, ta), a.mk_fvar(66, s1), a.mk_fvar(67, q), a.mk_fvar(68, fe))
                };
                let (e_ret, e_req, e_tau, e_flt) = {
                    let a = cp.arena_mut();
                    let c_ret = a.mk_const(C_STEP_RET, vec![s1, q, ta]);
                    let a_ret = a.mk_app(c_ret, av_c);
                    let c_req = a.mk_const(C_STEP_REQ, vec![s1, q, ta]);
                    let a_req = mk_app2(a, c_req, s1_c, q1_c);
                    let c_tau = a.mk_const(C_STEP_TAU, vec![s1, q, ta]);
                    let a_tau = a.mk_app(c_tau, s1_c);
                    let c_flt = a.mk_const(C_STEP_FAULT, vec![s1, q, ta]);
                    let a_flt = a.mk_app(c_flt, ev1_c);
                    (
                        a.mk_eq_typed(t_sr1, m_sr, a_ret),
                        a.mk_eq_typed(t_sr1, m_sr, a_req),
                        a.mk_eq_typed(t_sr1, m_sr, a_tau),
                        a.mk_eq_typed(t_sr1, m_sr, a_flt),
                    )
                };
                let ex_ret = mk_c_exists(cp.arena_mut(), 65, ta, e_ret);
                let ex_req_q = mk_c_exists(cp.arena_mut(), 67, q, e_req);
                let ex_req = mk_c_exists(cp.arena_mut(), 66, s1, ex_req_q);
                let ex_tau = mk_c_exists(cp.arena_mut(), 66, s1, e_tau);
                let ex_flt = mk_c_exists(cp.arena_mut(), 68, fe, e_flt);
                let d_tf = mk_c_or(cp.arena_mut(), ex_tau, ex_flt);
                let d_rtf = mk_c_or(cp.arena_mut(), ex_req, d_tf);

                let (sim_on_ret, sim_on_req, sim_on_tau, sim_on_flt) =
                    build_fwd_sim_step_branches(cp.arena_mut(), sa, sb, q, tc, rel, if forward { sr_r_tm } else { sr_l_tm });
                let rw_sim_lhs = |cp: &mut CombProof<'_>, eq_s: Step| -> Result<Step, CombError> {
                    let ctx = {
                        let a = cp.arena_mut();
                        let t_sa = ty_step_res(a, sa, q, tc);
                        let v = a.mk_fvar(95, t_sa);
                        let cc = a.mk_const(C_STEP_RES_CASE, vec![sa, q, tc, b]);
                        let body = mk_app_many(a, cc, &[v, sim_on_ret, sim_on_req, sim_on_tau, sim_on_flt]);
                        mk_lam(a, 95, t_sa, body)
                    };
                    cp.rewrite_ctx(ctx, eq_s)
                };
                let r_m12_fr = cp.refl(m12_fr)?;
                let r_m12_fq = cp.refl(m12_fq)?;
                let r_m12_ft = cp.refl(m12_ft)?;
                let r_m12_ff = cp.refl(m12_ff)?;
                let r_r_fr = cp.refl(r_fr)?;
                let r_r_fq = cp.refl(r_fq)?;
                let r_r_ft = cp.refl(r_ft)?;
                let r_r_ff = cp.refl(r_ff)?;

                // Case m -> StepRet av_c => delegate to finish_k1_step!
                let m_ret = {
                    let h_ex = cp.assume(ex_ret);
                    let h_e = cp.assume(e_ret);
                    let m12_rw = cp.app_many_eq(c_sc_12, &[h_e, r_m12_fr, r_m12_fq, r_m12_ft, r_m12_ff])?;
                    let m12_red = use_step_res_case_ret(cp, step_res_case_ret, s1, q, ta, sres_12, av_c, m12_fr, m12_fq, m12_ft, m12_ff)?;
                    let m12_bt = cp.beta(m12_fr, av_c)?;
                    let m12_e = cp.trans_chain(&[m12_rw, m12_red, m12_bt])?;
                    let l_sc_rw = cp.app_many_eq(c_sc_l, &[m12_e, r_l_fr, r_l_fq, r_l_ft, r_l_ff])?;
                    let eq_l_k1 = cp.trans(eq_sl_1, l_sc_rw)?;

                    let r_rw = cp.app_many_eq(c_sc_r, &[h_e, r_r_fr, r_r_fq, r_r_ft, r_r_ff])?;
                    let r_red = use_step_res_case_ret(cp, step_res_case_ret, s1, q, ta, sres_r, av_c, r_fr, r_fq, r_ft, r_ff)?;
                    let r_bt = cp.beta(r_fr, av_c)?;
                    let r_0 = cp.trans_chain(&[eq_sr_1, r_rw, r_red, r_bt])?;
                    let (k1a, k1a_in, inl_k1a_in, c_in23, c_st23) = {
                        let a = cp.arena_mut();
                        let k1a = a.mk_app(k1, av_c);
                        let c_in2 = a.mk_const(C_ITREE_INIT, vec![s2, q, p, tb]);
                        let k1a_in = a.mk_app(c_in2, k1a);
                        let inl_k1a_in = mk_inl(a, s2, b_s3, k1a_in);
                        let c_in23 = a.mk_const(C_ITREE_INIT, vec![st23, q, p, tc]);
                        let c_st23 = a.mk_const(C_ITREE_STEP, vec![st23, q, p, tc]);
                        (k1a, k1a_in, inl_k1a_in, c_in23, c_st23)
                    };
                    let (in_23, _rc_23, st_23, _rc_fn_23, st_fn_23) = unfold_bind_all(cp, s2, s3, tb, tc, k1a, k2)?;
                    let b_kr = cp.beta(k_rhs, av_c)?;
                    let a_in23 = cp.app_eq(c_in23, b_kr)?;
                    let eq_in23 = cp.trans(a_in23, in_23)?;
                    let app_st23 = cp.app_eq(c_st23, b_kr)?;
                    let eq_st23_fn = cp.trans(app_st23, st_23)?;
                    let eq_23_c1 = cp.mk_comb(eq_st23_fn, eq_in23)?;
                    let eq_23_c2 = cp.mk_comb(eq_23_c1, r_pr)?;
                    let b_st23 = cp.beta_reduce_n(st_fn_23, &[inl_k1a_in, prep])?;
                    let eq_23_step = cp.trans(eq_23_c2, b_st23)?;
                    let sc23 = match cp.arena().terms.get(eq_23_step.concl)?.clone() {
                        holw_core::hol::TermKind::App(_, rhs) => rhs,
                        _ => return Err(CombError::Rule("expected eq")),
                    };
                    let (fl23, fr23) = dest_sc(cp.arena(), sc23)?;
                    let sres_23 = ty_step_res(cp.arena_mut(), st23, q, tc);
                    let sc23_red = sum_case_inl_step(cp, pc, s2, b_s3, sres_23, fl23, fr23, k1a_in)?;
                    let b_fl23 = cp.beta(fl23, k1a_in)?;
                    let eq_23_inl = cp.trans_chain(&[eq_23_step, sc23_red, b_fl23])?;
                    let (lift_r_a, map_r_app) = {
                        let a = cp.arena_mut();
                        let zv = a.mk_fvar(15, st23);
                        let pr_az = mk_pair(a, ta, st23, av_c, zv);
                        let inr_az = mk_inr(a, s1, a_st23, pr_az);
                        let lift_r_a = mk_lam(a, 15, st23, inr_az);
                        let c_mr = a.mk_const(C_STEP_RES_MAP_STATE, vec![st23, q, tc, st_r]);
                        let map_r_app = a.mk_app(c_mr, lift_r_a);
                        (lift_r_a, map_r_app)
                    };
                    let mr_23 = cp.app_eq(map_r_app, eq_23_inl)?;
                    let eq_r_k1 = cp.trans(r_0, mr_23)?;
                    let g = finish_k1_step(cp, av_c, k1a_in, eq_l_k1, eq_r_k1, lift_r_a)?;
                    cp.exists_elim(l, h_ex, 65, ta, g)?
                };

                // Case m -> StepReq s1_c q1_c
                let m_req = {
                    let h_ex_s = cp.assume(ex_req);
                    let h_ex_q = cp.assume(ex_req_q);
                    let h_e = cp.assume(e_req);
                    let inl_s1 = mk_inl(cp.arena_mut(), s1, a_s2, s1_c);
                    let m12_rw = cp.app_many_eq(c_sc_12, &[h_e, r_m12_fr, r_m12_fq, r_m12_ft, r_m12_ff])?;
                    let m12_red = use_step_res_case_req(cp, step_res_case_req, s1, q, ta, sres_12, s1_c, q1_c, m12_fr, m12_fq, m12_ft, m12_ff)?;
                    let m12_bt = cp.beta_reduce_n(m12_fq, &[s1_c, q1_c])?;
                    let m12_e = cp.trans_chain(&[m12_rw, m12_red, m12_bt])?;
                    let l_rw = cp.app_many_eq(c_sc_l, &[m12_e, r_l_fr, r_l_fq, r_l_ft, r_l_ff])?;
                    let l_red = use_step_res_case_req(cp, step_res_case_req, st12, q, tb, sres_l, inl_s1, q1_c, l_fr, l_fq, l_ft, l_ff)?;
                    let l_bt = cp.beta_reduce_n(l_fq, &[inl_s1, q1_c])?;
                    let eq_l_s = cp.trans_chain(&[eq_sl_1, l_rw, l_red, l_bt])?;

                    let r_rw = cp.app_many_eq(c_sc_r, &[h_e, r_r_fr, r_r_fq, r_r_ft, r_r_ff])?;
                    let r_red = use_step_res_case_req(cp, step_res_case_req, s1, q, ta, sres_r, s1_c, q1_c, r_fr, r_fq, r_ft, r_ff)?;
                    let r_bt = cp.beta_reduce_n(r_fq, &[s1_c, q1_c])?;
                    let eq_r_s = cp.trans_chain(&[eq_sr_1, r_rw, r_red, r_bt])?;

                    let sl_n = mk_inl(cp.arena_mut(), st12, b_s3, inl_s1);
                    let sr_n = mk_inl(cp.arena_mut(), s1, a_st23, s1_c);
                    let r_sln = cp.refl(sl_n)?;
                    let r_srn = cp.refl(sr_n)?;
                    let r_n = intro_r1(cp, forward, sl_n, sr_n, s1_c, r_sln, r_srn)?;
                    let (eq1, eq2, x1_n, x2_n) = if forward { (eq_l_s, eq_r_s, sl_n, sr_n) } else { (eq_r_s, eq_l_s, sr_n, sl_n) };
                    let cj = cp.conj(l, eq2, r_n)?;
                    let pred_ex = {
                        let a = cp.arena_mut();
                        let sr2_t = if forward { sr_r_tm } else { sr_l_tm };
                        let sr2_ty = ty_step_res(a, sb, q, tc);
                        let z2 = a.mk_fvar(23, sb);
                        let c_rq = a.mk_const(C_STEP_REQ, vec![sb, q, tc]);
                        let a_rq = mk_app2(a, c_rq, z2, q1_c);
                        let e_sr2 = a.mk_eq_typed(sr2_ty, sr2_t, a_rq);
                        let r_app = mk_app2(a, rel, x1_n, z2);
                        let body = mk_c_and(a, e_sr2, r_app);
                        mk_lam(a, 23, sb, body)
                    };
                    let ex_w = cp.exists_intro(l, sb, pred_ex, x2_n, cj)?;
                    let rw = rw_sim_lhs(cp, eq1)?;
                    let red = use_step_res_case_req(cp, step_res_case_req, sa, q, tc, b, x1_n, q1_c, sim_on_ret, sim_on_req, sim_on_tau, sim_on_flt)?;
                    let bt = cp.beta_reduce_n(sim_on_req, &[x1_n, q1_c])?;
                    let tr = cp.trans_chain(&[rw, red, bt])?;
                    let g = cp.eq_mp_rev(tr, ex_w)?;
                    let g_q = cp.exists_elim(l, h_ex_q, 67, q, g)?;
                    cp.exists_elim(l, h_ex_s, 66, s1, g_q)?
                };

                // Case m -> StepTau s1_c
                let m_tau = {
                    let h_ex = cp.assume(ex_tau);
                    let h_e = cp.assume(e_tau);
                    let inl_s1 = mk_inl(cp.arena_mut(), s1, a_s2, s1_c);
                    let m12_rw = cp.app_many_eq(c_sc_12, &[h_e, r_m12_fr, r_m12_fq, r_m12_ft, r_m12_ff])?;
                    let m12_red = use_step_res_case_tau(cp, step_res_case_tau, s1, q, ta, sres_12, s1_c, m12_fr, m12_fq, m12_ft, m12_ff)?;
                    let m12_bt = cp.beta(m12_ft, s1_c)?;
                    let m12_e = cp.trans_chain(&[m12_rw, m12_red, m12_bt])?;
                    let l_rw = cp.app_many_eq(c_sc_l, &[m12_e, r_l_fr, r_l_fq, r_l_ft, r_l_ff])?;
                    let l_red = use_step_res_case_tau(cp, step_res_case_tau, st12, q, tb, sres_l, inl_s1, l_fr, l_fq, l_ft, l_ff)?;
                    let l_bt = cp.beta(l_ft, inl_s1)?;
                    let eq_l_s = cp.trans_chain(&[eq_sl_1, l_rw, l_red, l_bt])?;

                    let r_rw = cp.app_many_eq(c_sc_r, &[h_e, r_r_fr, r_r_fq, r_r_ft, r_r_ff])?;
                    let r_red = use_step_res_case_tau(cp, step_res_case_tau, s1, q, ta, sres_r, s1_c, r_fr, r_fq, r_ft, r_ff)?;
                    let r_bt = cp.beta(r_ft, s1_c)?;
                    let eq_r_s = cp.trans_chain(&[eq_sr_1, r_rw, r_red, r_bt])?;

                    let sl_n = mk_inl(cp.arena_mut(), st12, b_s3, inl_s1);
                    let sr_n = mk_inl(cp.arena_mut(), s1, a_st23, s1_c);
                    let r_sln = cp.refl(sl_n)?;
                    let r_srn = cp.refl(sr_n)?;
                    let r_n = intro_r1(cp, forward, sl_n, sr_n, s1_c, r_sln, r_srn)?;
                    let (eq1, eq2, x1_n, x2_n) = if forward { (eq_l_s, eq_r_s, sl_n, sr_n) } else { (eq_r_s, eq_l_s, sr_n, sl_n) };
                    let cj = cp.conj(l, eq2, r_n)?;
                    let pred_ex = {
                        let a = cp.arena_mut();
                        let sr2_t = if forward { sr_r_tm } else { sr_l_tm };
                        let sr2_ty = ty_step_res(a, sb, q, tc);
                        let z2 = a.mk_fvar(23, sb);
                        let c_t = a.mk_const(C_STEP_TAU, vec![sb, q, tc]);
                        let a_t = a.mk_app(c_t, z2);
                        let e_sr2 = a.mk_eq_typed(sr2_ty, sr2_t, a_t);
                        let r_app = mk_app2(a, rel, x1_n, z2);
                        let body = mk_c_and(a, e_sr2, r_app);
                        mk_lam(a, 23, sb, body)
                    };
                    let ex_w = cp.exists_intro(l, sb, pred_ex, x2_n, cj)?;
                    let rw = rw_sim_lhs(cp, eq1)?;
                    let red = use_step_res_case_tau(cp, step_res_case_tau, sa, q, tc, b, x1_n, sim_on_ret, sim_on_req, sim_on_tau, sim_on_flt)?;
                    let bt = cp.beta(sim_on_tau, x1_n)?;
                    let tr = cp.trans_chain(&[rw, red, bt])?;
                    let g = cp.eq_mp_rev(tr, ex_w)?;
                    cp.exists_elim(l, h_ex, 66, s1, g)?
                };

                // Case m -> StepFault ev1_c
                let m_flt = {
                    let h_ex = cp.assume(ex_flt);
                    let h_e = cp.assume(e_flt);
                    let m12_rw = cp.app_many_eq(c_sc_12, &[h_e, r_m12_fr, r_m12_fq, r_m12_ft, r_m12_ff])?;
                    let m12_red = use_step_res_case_fault(cp, step_res_case_fault, s1, q, ta, sres_12, ev1_c, m12_fr, m12_fq, m12_ft, m12_ff)?;
                    let m12_e = cp.trans(m12_rw, m12_red)?;
                    let l_rw = cp.app_many_eq(c_sc_l, &[m12_e, r_l_fr, r_l_fq, r_l_ft, r_l_ff])?;
                    let l_red = use_step_res_case_fault(cp, step_res_case_fault, st12, q, tb, sres_l, ev1_c, l_fr, l_fq, l_ft, l_ff)?;
                    let eq_l_s = cp.trans_chain(&[eq_sl_1, l_rw, l_red])?;

                    let r_rw = cp.app_many_eq(c_sc_r, &[h_e, r_r_fr, r_r_fq, r_r_ft, r_r_ff])?;
                    let r_red = use_step_res_case_fault(cp, step_res_case_fault, s1, q, ta, sres_r, ev1_c, r_fr, r_fq, r_ft, r_ff)?;
                    let eq_r_s = cp.trans_chain(&[eq_sr_1, r_rw, r_red])?;

                    let (eq1, eq2) = if forward { (eq_l_s, eq_r_s) } else { (eq_r_s, eq_l_s) };
                    let rw = rw_sim_lhs(cp, eq1)?;
                    let red = use_step_res_case_fault(cp, step_res_case_fault, sa, q, tc, b, ev1_c, sim_on_ret, sim_on_req, sim_on_tau, sim_on_flt)?;
                    let bt = cp.beta(sim_on_flt, ev1_c)?;
                    let tr = cp.trans_chain(&[rw, red, bt])?;
                    let g = cp.eq_mp_rev(tr, eq2)?;
                    cp.exists_elim(l, h_ex, 68, fe, g)?
                };

                let a_dtf = cp.assume(d_tf);
                let o1 = or_elim_disch(cp, l, a_dtf, ex_tau, m_tau, ex_flt, m_flt)?;
                let a_drtf = cp.assume(d_rtf);
                let o2 = or_elim_disch(cp, l, a_drtf, ex_req, m_req, d_tf, o1)?;
                let sm = or_elim_disch(cp, l, m_cases, ex_ret, m_ret, d_rtf, o2)?;
                let fa_p = cp.forall_intro(l, 12, opt_p, sm)?;
                let g = cp.conj(l, rec_ok, fa_p)?;
                cp.exists_elim(l, h_ex, 60, s1, g)?
            };

            // ---- Branch 2: sl = Inl (Inr (av, x2)) ∧ sr = Inr (av, Inl x2) ----
            let br_2 = {
                let h_ex_a = cp.assume(c2_tm);
                let (av_v, x2_v, inr_a_x2, inl_x2, conj2_tm, ex_x2_tm) = {
                    let a = cp.arena_mut();
                    let av_v = a.mk_fvar(61, ta);
                    let x2_v = a.mk_fvar(62, s2);
                    let pr_ax2 = mk_pair(a, ta, s2, av_v, x2_v);
                    let inr_a_x2 = mk_inr(a, s1, a_s2, pr_ax2);
                    let l2 = mk_inl(a, st12, b_s3, inr_a_x2);
                    let inl_x2 = mk_inl(a, s2, b_s3, x2_v);
                    let pr_aix2 = mk_pair(a, ta, st23, av_v, inl_x2);
                    let r2 = mk_inr(a, s1, a_st23, pr_aix2);
                    let e1 = a.mk_eq_typed(st_l, sl, l2);
                    let e2 = a.mk_eq_typed(st_r, sr, r2);
                    let conj2_tm = mk_c_and(a, e1, e2);
                    let ex_x2_tm = mk_c_exists(a, 62, s2, conj2_tm);
                    (av_v, x2_v, inr_a_x2, inl_x2, conj2_tm, ex_x2_tm)
                };
                let h_ex_x2 = cp.assume(ex_x2_tm);
                let h_c2 = cp.assume(conj2_tm);
                let eq_sl = cp.conj_l(l, h_c2)?;
                let eq_sr = cp.conj_r(l, h_c2)?;

                let k1a = cp.arena_mut().mk_app(k1, av_v);
                let (_in_23, rc_23, st_23, rc_fn_23, st_fn_23) = unfold_bind_all(cp, s2, s3, tb, tc, k1a, k2)?;
                let b_kr = cp.beta(k_rhs, av_v)?;

                // recover
                let rc_l0 = cp.app_eq(rc_l_m, eq_sl)?;
                let rc_l1 = red_rec_inl(cp, st12, b_s3, st_l, rc_l, rc_fn_l, inr_a_x2)?;
                let rc_12_i = red_rec_inr(cp, s1, ta, s2, tb, st12, rc_12, rc_fn_12, k1, av_v, x2_v)?;
                let rc_l2 = cp.app_eq(inl_st12_c, rc_12_i)?;
                let eq_rec_l = cp.trans_chain(&[rc_l0, rc_l1, rc_l2])?;

                let rc_r0 = cp.app_eq(rc_r_m, eq_sr)?;
                let rc_r1 = red_rec_inr(cp, s1, ta, st23, tc, st_r, rc_r, rc_fn_r, k_rhs, av_v, inl_x2)?;
                let c_rc23 = cp.arena_mut().mk_const(C_ITREE_RECOVER, vec![st23, q, p, tc]);
                let a_rc23 = cp.app_eq(c_rc23, b_kr)?;
                let r_ix2 = cp.refl(inl_x2)?;
                let c_rc23_i = cp.mk_comb(a_rc23, r_ix2)?;
                let red_rc23 = red_rec_inl(cp, s2, b_s3, st23, rc_23, rc_fn_23, x2_v)?;
                let rc_23_i = cp.trans(c_rc23_i, red_rc23)?;
                let c_pr_r = cp.arena_mut().mk_const(crate::logic::C_PAIR, vec![ta, st23]);
                let c_inr_r = cp.arena_mut().mk_const(crate::proof_combinators::C_INR, vec![s1, a_st23]);
                let r_av = cp.refl(av_v)?;
                let pr_rc_r = cp.app2_eq(c_pr_r, r_av, rc_23_i)?;
                let inr_rc_r = cp.app_eq(c_inr_r, pr_rc_r)?;
                let eq_rec_r = cp.trans_chain(&[rc_r0, rc_r1, inr_rc_r])?;
                let rec_x2 = {
                    let a = cp.arena_mut();
                    let c_rc2 = a.mk_const(C_ITREE_RECOVER, vec![s2, q, p, tb]);
                    let rc2_k1a = a.mk_app(c_rc2, k1a);
                    a.mk_app(rc2_k1a, x2_v)
                };
                let rec_ok = intro_r2(cp, forward, rec_sl, rec_sr, av_v, rec_x2, eq_rec_l, eq_rec_r)?;

                // step -> delegate to finish_k1_step!
                let a_st_l = cp.app_eq(st_l_m, eq_sl)?;
                let c_st_l_e = cp.mk_comb(a_st_l, r_pr)?;
                let red_st_l = red_step_inl(cp, st12, b_s3, st_l, tc, st_l_eq, st_fn_l, inr_a_x2, prep)?;
                let eq_sl_0 = cp.trans(c_st_l_e, red_st_l)?;
                let (eq_m12_s, _) = red_step_inr(cp, s1, ta, s2, tb, st12, st_12, st_fn_12, k1, av_v, x2_v, prep)?;
                let l_rhs0 = match cp.arena().terms.get(eq_sl_0.concl)?.clone() {
                    holw_core::hol::TermKind::App(_, rhs) => rhs,
                    _ => return Err(CombError::Rule("expected eq")),
                };
                let (l_fr, l_fq, l_ft, l_ff) = extract_step_res_case_branches(cp.arena(), l_rhs0)?;
                let sres_l = ty_step_res(cp.arena_mut(), st_l, q, tc);
                let c_sc_l = cp.arena_mut().mk_const(C_STEP_RES_CASE, vec![st12, q, tb, sres_l]);
                let r_l_fr = cp.refl(l_fr)?;
                let r_l_fq = cp.refl(l_fq)?;
                let r_l_ft = cp.refl(l_ft)?;
                let r_l_ff = cp.refl(l_ff)?;
                let sc_l_rw = cp.app_many_eq(c_sc_l, &[eq_m12_s, r_l_fr, r_l_fq, r_l_ft, r_l_ff])?;
                let eq_l_k1 = cp.trans(eq_sl_0, sc_l_rw)?;

                let (eq_sr_0, lift_r_a) = red_step_inr(cp, s1, ta, st23, tc, st_r, st_r_eq, st_fn_r, k_rhs, av_v, inl_x2, prep)?;
                let c_st23 = cp.arena_mut().mk_const(C_ITREE_STEP, vec![st23, q, p, tc]);
                let a_st23 = cp.app_eq(c_st23, b_kr)?;
                let c_st23_1 = cp.mk_comb(a_st23, r_ix2)?;
                let c_st23_2 = cp.mk_comb(c_st23_1, r_pr)?;
                let red_23_inl = red_step_inl(cp, s2, b_s3, st23, tc, st_23, st_fn_23, x2_v, prep)?;
                let eq_23_inl = cp.trans(c_st23_2, red_23_inl)?;
                let map_r_app = {
                    let a = cp.arena_mut();
                    let c_mr = a.mk_const(C_STEP_RES_MAP_STATE, vec![st23, q, tc, st_r]);
                    a.mk_app(c_mr, lift_r_a)
                };
                let a_st_r = cp.app_eq(st_r_m, eq_sr)?;
                let c_st_r_e = cp.mk_comb(a_st_r, r_pr)?;
                let mr_23 = cp.app_eq(map_r_app, eq_23_inl)?;
                let eq_r_k1 = cp.trans_chain(&[c_st_r_e, eq_sr_0, mr_23])?;
                let sm = finish_k1_step(cp, av_v, x2_v, eq_l_k1, eq_r_k1, lift_r_a)?;
                let fa_p = cp.forall_intro(l, 12, opt_p, sm)?;
                let g = cp.conj(l, rec_ok, fa_p)?;
                let g_x2 = cp.exists_elim(l, h_ex_x2, 62, s2, g)?;
                cp.exists_elim(l, h_ex_a, 61, ta, g_x2)?
            };

            // ---- Branch 3: sl = Inr (bv, x3) ∧ sr = Inr (av, Inr (bv, x3)) ----
            let br_3 = {
                let h_ex_a = cp.assume(c3_tm);
                let (av_v, bv_v, x3_v, inr_b_x3, conj3_tm, ex_x3_tm, ex_b_tm) = {
                    let a = cp.arena_mut();
                    let av_v = a.mk_fvar(61, ta);
                    let bv_v = a.mk_fvar(63, tb);
                    let x3_v = a.mk_fvar(64, s3);
                    let pr_bx3 = mk_pair(a, tb, s3, bv_v, x3_v);
                    let l3 = mk_inr(a, st12, b_s3, pr_bx3);
                    let inr_b_x3 = mk_inr(a, s2, b_s3, pr_bx3);
                    let pr_abx3 = mk_pair(a, ta, st23, av_v, inr_b_x3);
                    let r3 = mk_inr(a, s1, a_st23, pr_abx3);
                    let e1 = a.mk_eq_typed(st_l, sl, l3);
                    let e2 = a.mk_eq_typed(st_r, sr, r3);
                    let conj3_tm = mk_c_and(a, e1, e2);
                    let ex_x3_tm = mk_c_exists(a, 64, s3, conj3_tm);
                    let ex_b_tm = mk_c_exists(a, 63, tb, ex_x3_tm);
                    (av_v, bv_v, x3_v, inr_b_x3, conj3_tm, ex_x3_tm, ex_b_tm)
                };
                let h_ex_b = cp.assume(ex_b_tm);
                let h_ex_x3 = cp.assume(ex_x3_tm);
                let h_c3 = cp.assume(conj3_tm);
                let eq_sl = cp.conj_l(l, h_c3)?;
                let eq_sr = cp.conj_r(l, h_c3)?;

                let k1a = cp.arena_mut().mk_app(k1, av_v);
                let (_in_23, rc_23, st_23, rc_fn_23, st_fn_23) = unfold_bind_all(cp, s2, s3, tb, tc, k1a, k2)?;
                let b_kr = cp.beta(k_rhs, av_v)?;

                // recover
                let rc_l0 = cp.app_eq(rc_l_m, eq_sl)?;
                let rc_l1 = red_rec_inr(cp, st12, tb, s3, tc, st_l, rc_l, rc_fn_l, k2, bv_v, x3_v)?;
                let eq_rec_l = cp.trans(rc_l0, rc_l1)?;
                let rc_r0 = cp.app_eq(rc_r_m, eq_sr)?;
                let rc_r1 = red_rec_inr(cp, s1, ta, st23, tc, st_r, rc_r, rc_fn_r, k_rhs, av_v, inr_b_x3)?;
                let c_rc23 = cp.arena_mut().mk_const(C_ITREE_RECOVER, vec![st23, q, p, tc]);
                let a_rc23 = cp.app_eq(c_rc23, b_kr)?;
                let r_ibx3 = cp.refl(inr_b_x3)?;
                let c_rc23_i = cp.mk_comb(a_rc23, r_ibx3)?;
                let red_rc23 = red_rec_inr(cp, s2, tb, s3, tc, st23, rc_23, rc_fn_23, k2, bv_v, x3_v)?;
                let rc_23_i = cp.trans(c_rc23_i, red_rc23)?;
                let c_pr_r = cp.arena_mut().mk_const(crate::logic::C_PAIR, vec![ta, st23]);
                let c_inr_r = cp.arena_mut().mk_const(crate::proof_combinators::C_INR, vec![s1, a_st23]);
                let r_av = cp.refl(av_v)?;
                let pr_rc_r = cp.app2_eq(c_pr_r, r_av, rc_23_i)?;
                let inr_rc_r = cp.app_eq(c_inr_r, pr_rc_r)?;
                let eq_rec_r = cp.trans_chain(&[rc_r0, rc_r1, inr_rc_r])?;
                let rec_x3 = {
                    let a = cp.arena_mut();
                    let k2b = a.mk_app(k2, bv_v);
                    let c_rc3 = a.mk_const(C_ITREE_RECOVER, vec![s3, q, p, tc]);
                    let rc3_k2b = a.mk_app(c_rc3, k2b);
                    a.mk_app(rc3_k2b, x3_v)
                };
                let rec_ok = intro_r3(cp, forward, rec_sl, rec_sr, av_v, bv_v, rec_x3, eq_rec_l, eq_rec_r)?;

                // step -> delegate to finish_k2_step!
                let (eq_sl_0, fl_t) = red_step_inr(cp, st12, tb, s3, tc, st_l, st_l_eq, st_fn_l, k2, bv_v, x3_v, prep)?;
                let a_st_l = cp.app_eq(st_l_m, eq_sl)?;
                let c_st_l_e = cp.mk_comb(a_st_l, r_pr)?;
                let eq_l_k2 = cp.trans(c_st_l_e, eq_sl_0)?;

                let (eq_sr_0, lift_r_a) = red_step_inr(cp, s1, ta, st23, tc, st_r, st_r_eq, st_fn_r, k_rhs, av_v, inr_b_x3, prep)?;
                let c_st23 = cp.arena_mut().mk_const(C_ITREE_STEP, vec![st23, q, p, tc]);
                let (eq_23_inr_0, g_23) = red_step_inr(cp, s2, tb, s3, tc, st23, st_23, st_fn_23, k2, bv_v, x3_v, prep)?;
                let a_st23 = cp.app_eq(c_st23, b_kr)?;
                let c_st23_1 = cp.mk_comb(a_st23, r_ibx3)?;
                let c_st23_2 = cp.mk_comb(c_st23_1, r_pr)?;
                let eq_23_inr = cp.trans(c_st23_2, eq_23_inr_0)?;
                let (map_r_app, k2b_sr) = {
                    let a = cp.arena_mut();
                    let c_mr = a.mk_const(C_STEP_RES_MAP_STATE, vec![st23, q, tc, st_r]);
                    let map_r_app = a.mk_app(c_mr, lift_r_a);
                    let k2b = a.mk_app(k2, bv_v);
                    let c_st3 = a.mk_const(C_ITREE_STEP, vec![s3, q, p, tc]);
                    let st3_k2b = a.mk_app(c_st3, k2b);
                    let k2b_sr = mk_app2(a, st3_k2b, x3_v, prep);
                    (map_r_app, k2b_sr)
                };
                let (comp_eq, fr_t) = prove_map_compose(cp, s3, st23, st_r, lift_r_a, g_23, k2b_sr)?;
                let a_st_r = cp.app_eq(st_r_m, eq_sr)?;
                let c_st_r_e = cp.mk_comb(a_st_r, r_pr)?;
                let mr_23 = cp.app_eq(map_r_app, eq_23_inr)?;
                let eq_r_k2 = cp.trans_chain(&[c_st_r_e, eq_sr_0, mr_23, comp_eq])?;
                let sm = finish_k2_step(cp, av_v, bv_v, x3_v, eq_l_k2, fl_t, eq_r_k2, fr_t, lift_r_a, g_23)?;
                let fa_p = cp.forall_intro(l, 12, opt_p, sm)?;
                let g = cp.conj(l, rec_ok, fa_p)?;
                let g_x3 = cp.exists_elim(l, h_ex_x3, 64, s3, g)?;
                let g_b = cp.exists_elim(l, h_ex_b, 63, tb, g_x3)?;
                cp.exists_elim(l, h_ex_a, 61, ta, g_b)?
            };

            let a_d23 = cp.assume(d23_tm);
            let o23 = or_elim_disch(cp, l, a_d23, c2_tm, br_2, c3_tm, br_3)?;
            let both = or_elim_disch(cp, l, h_or_all, c1_tm, br_1, d23_tm, o23)?;
            let imp = cp.disch(l, r_hyp_tm, both)?;
            let fa_all = cp.forall_intro_many(l, &[(10, sa), (11, sb)], imp)?;
            let cj = cp.conj(l, init_ok, fa_all)?;
            cp.eq_mp_rev(u_fs, cj)
        };

        let sim_fwd = prove_dir(cp, true)?;
        let sim_bwd = prove_dir(cp, false)?;
        let ref12 = use_sim_implies_refines(
            cp, l, itree_sim_implies_trace_refines, st_l, st_r, q, p, tc, w, sig, h, r_fwd, lhs_m, rhs_m, wv, sim_fwd,
        )?;
        let ref21 = use_sim_implies_refines(
            cp, l, itree_sim_implies_trace_refines, st_r, st_l, q, p, tc, w, sig, h, r_bwd, rhs_m, lhs_m, wv, sim_bwd,
        )?;
        use_refines_antisym_equiv(
            cp, l, itree_refines_antisym_equiv, st_l, st_r, q, p, tc, w, sig, h, lhs_m, rhs_m, wv, ref12, ref21,
        )
    })?;

    Ok((itree_bind_ret_right, itree_bind_ret_left, itree_bind_assoc))
}
