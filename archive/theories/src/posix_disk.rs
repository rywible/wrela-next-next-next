//! Pure `0x07` `PosixDisk` crash-consistency model, `collision_free_on(h, seen)`
//! hash-chained block framing & recovery, `DurableOnAck` theorems, and formal
//! negative controls (`archive/theories/src/posix_disk.rs`, ID block `0x3031_xxxx`).
//!
//! Conforms to Stage 6 Lock 3 ABI Specification (§1.1, §1.3, §2.2):
//! - Strictly conservative `DefConst` / witnessed `DefType` definitions only.
//! - Every admitted theorem replays under `used_axioms <= 0x07` (`conditional_bridges = 0`)
//!   with zero hypotheses and zero global hash-injectivity axioms.
//! - Zero panicking constructs (`unwrap`, `expect`, `panic!`, `todo!`, `unsafe`) in
//!   non-test code.

use holw_core::core::Core;
use holw_core::hol::{ConstSig, HolArena, TermId, TypeId};
use holw_core::sha256::Hash;
use holw_sdk::{mk_c_and, mk_c_imp, mk_c_true};

use crate::bv::{
    admit_bv_theory, mk_bv32_of_nat, mk_bv32_rep, mk_bv64_of_nat, mk_bv64_rep, mk_bv8_of_nat,
    mk_bv8_zero, mk_le4_to_u32, mk_le8_to_u64, mk_u32_to_le4, mk_u64_to_le8, register_bv_sigs,
    ty_bv32, ty_bv64, ty_bv8, ty_byte4, ty_byte8, BvTheoryHashes, C_BV32_MOD, C_BV64_ADD,
    C_BV64_MOD, C_BV64_ONE, C_BV64_ZERO, C_BV8_MOD, C_BV8_ONE,
};
use crate::godel_switch::{
    mk_list_len, mk_list_nth, mk_nat_add, mk_nat_le, mk_nat_lt, mk_nat_mul, mk_nat_numeral,
    mk_nat_rec, mk_none, mk_opt_case, mk_some, ty_option, NatArithHashes, C_LIST_LEN, C_NAT_ADD,
    C_NAT_LE, C_NAT_LT, C_NAT_MUL, C_OPT_CASE,
};
use crate::logic::{
    mk_app2, mk_app3, mk_app_many, mk_c_cond, mk_c_exists, mk_c_false, mk_c_forall, mk_c_not,
    mk_c_or, mk_fst, mk_lam, mk_lam_many, mk_pair, mk_snd, ty_pair, LogicHashes, Step, TheoryArena,
    TypeBijectionHashes, C_COND, C_PAIR,
};
use crate::nat_list::{
    mk_append, mk_cons, mk_list_fold, mk_nat_suc, mk_nat_zero, mk_nil, ty_list, ty_nat,
    NatListHashes, C_APPEND, C_CONS, C_LIST_FOLD, C_NAT_SUC,
};
use crate::proof_combinators::{
    admit_def_const_safe, admit_enum_def_type, admit_factored_thm, admit_record_def_type,
    admit_subtype_def_type, admit_unfold_safe, mk_inl, mk_inr, mk_sum_case, ty_fun_many, ty_sum,
    CombError, CombProof, EnumDefTypeHashes, ProofCombinatorHashes, RecordDefTypeHashes,
};

// ============================================================================
// Dedicated Constant & Type ID Block (`0x3031_0000..=0x3031_FFFF`)
// ============================================================================

pub const POSIX_DISK_ID_RANGE: (u32, u32) = (0x3031_0000, 0x3031_FFFF);

// List & finite-set collision-freedom combinators (`0x3031_0001..0x3031_002F`)
pub const C_LIST_MEM: u32 = 0x3031_0001;
pub const C_LIST_FILTER: u32 = 0x3031_0002;
pub const C_LIST_HEAD_OPT: u32 = 0x3031_0003;
pub const C_LIST_HEAD_OR: u32 = 0x3031_0004;
pub const C_LIST_TAIL: u32 = 0x3031_0005;
pub const C_LIST_REPLICATE: u32 = 0x3031_0006;
pub const C_LIST_TAKE: u32 = 0x3031_0007;
pub const C_LIST_DROP: u32 = 0x3031_0008;
pub const C_LIST_NTH_OR: u32 = 0x3031_0009;
pub const C_LIST_SET_AT: u32 = 0x3031_000A;
pub const C_TABULATE_FROM: u32 = 0x3031_000B;
pub const C_SUBSET_REORDER: u32 = 0x3031_000C;
pub const C_COLLISION_FREE_ON: u32 = 0x3031_0020;

// Digest128: witnessed 128-byte subtype of `List Bv8` (`0x3031_0030..0x3031_003F`)
pub const TY_DIGEST128: u32 = 0x3031_0030;
pub const C_IS_DIGEST128_REP: u32 = 0x3031_0031;
pub const C_ABS_DIGEST128: u32 = 0x3031_0032;
pub const C_REP_DIGEST128: u32 = 0x3031_0033;
pub const C_DIGEST128_ZERO: u32 = 0x3031_0034;

// Sector512: Vector 512 Bv8 (`0x3031_0040..0x3031_004F`)
pub const TY_SECTOR512: u32 = 0x3031_0040;
pub const C_ABS_SECTOR512: u32 = 0x3031_0041;
pub const C_REP_SECTOR512: u32 = 0x3031_0042;
pub const C_MK_SECTOR512: u32 = 0x3031_0043;
pub const C_SEC512_BYTE: u32 = 0x3031_0044;
pub const C_SECTOR512_ZERO: u32 = 0x3031_0045;
pub const C_TEAR_SECTOR512: u32 = 0x3031_0046;
pub const C_SECTOR512_TO_BYTES: u32 = 0x3031_0047;
pub const C_BYTES_TO_SECTOR512: u32 = 0x3031_0048;

// Sector4K: Vector 8 Sector512 (`0x3031_0050..0x3031_005F`)
pub const TY_SECTOR4K: u32 = 0x3031_0050;
pub const C_ABS_SECTOR4K: u32 = 0x3031_0051;
pub const C_REP_SECTOR4K: u32 = 0x3031_0052;
pub const C_MK_SECTOR4K: u32 = 0x3031_0053;
pub const C_SEC4K_SUB: u32 = 0x3031_0054;
pub const C_SECTOR4K_ZERO: u32 = 0x3031_0055;
pub const C_TEAR_SECTOR4K: u32 = 0x3031_0056;
pub const C_CORRUPT_SECTOR: u32 = 0x3031_0057;
pub const C_SECTOR4K_TO_BYTES: u32 = 0x3031_0058;
pub const C_BYTES_TO_SECTOR4K: u32 = 0x3031_0059;

// FailEvent: (step_idx: Bv64, req_tag: Bv8, err_code: Bv32, raw_reply: Bytes)
pub const TY_FAIL_EVENT: u32 = 0x3031_0060;
pub const C_ABS_FAIL_EVENT: u32 = 0x3031_0061;
pub const C_REP_FAIL_EVENT: u32 = 0x3031_0062;
pub const C_MK_FAIL_EVENT: u32 = 0x3031_0063;
pub const C_FAIL_STEP_IDX: u32 = 0x3031_0064;
pub const C_FAIL_REQ_TAG: u32 = 0x3031_0065;
pub const C_FAIL_ERR_CODE: u32 = 0x3031_0066;
pub const C_FAIL_RAW_REPLY: u32 = 0x3031_0067;

// FdTarget: FdFile(InodeId, pos: Nat, flags: Bv32) | FdDir(DirId)
pub const TY_FD_TARGET: u32 = 0x3031_0070;
pub const C_ABS_FD_TARGET: u32 = 0x3031_0071;
pub const C_REP_FD_TARGET: u32 = 0x3031_0072;
pub const C_MK_FD_TARGET: u32 = 0x3031_0073;
pub const C_FD_TARGET_SUM: u32 = 0x3031_0074;
pub const C_FD_FILE: u32 = 0x3031_0075;
pub const C_FD_DIR: u32 = 0x3031_0076;
pub const C_FD_CASE: u32 = 0x3031_0077;

// PosixDisk: 8-field crash-consistency state record
pub const TY_POSIX_DISK: u32 = 0x3031_0080;
pub const C_ABS_POSIX_DISK: u32 = 0x3031_0081;
pub const C_REP_POSIX_DISK: u32 = 0x3031_0082;
pub const C_MK_POSIX_DISK: u32 = 0x3031_0083;
pub const C_DISK_INODES: u32 = 0x3031_0084;
pub const C_DISK_DURABLE_INODES: u32 = 0x3031_0085;
pub const C_DISK_DIRTY_WRITES: u32 = 0x3031_0086;
pub const C_DISK_DIR_ENTRIES: u32 = 0x3031_0087;
pub const C_DISK_DURABLE_DIR: u32 = 0x3031_0088;
pub const C_DISK_DIRTY_DIRS: u32 = 0x3031_0089;
pub const C_DISK_OPEN_FDS: u32 = 0x3031_008A;
pub const C_DISK_FAULT_LOG: u32 = 0x3031_008B;

// CrashSchedule: universally quantified crash schedule with 512B/4KB tearing + LyingDrive
pub const TY_CRASH_SCHED: u32 = 0x3031_0090;
pub const C_ABS_CRASH_SCHED: u32 = 0x3031_0091;
pub const C_REP_CRASH_SCHED: u32 = 0x3031_0092;
pub const C_MK_CRASH_SCHED: u32 = 0x3031_0093;
pub const C_SCHED_WRITES: u32 = 0x3031_0094;
pub const C_SCHED_SUB_MASK: u32 = 0x3031_0095;
pub const C_SCHED_TEAR_IDX: u32 = 0x3031_0096;
pub const C_SCHED_BYTE_CUT: u32 = 0x3031_0097;
pub const C_SCHED_DIRS: u32 = 0x3031_0098;
pub const C_SCHED_LYING_CORRUPT: u32 = 0x3031_0099;
pub const C_HONEST_DRIVE: u32 = 0x3031_009A;

// Disk transitions & C_POSIX_DISK_HANDLER (`0x3031_00A0..0x3031_00BF`)
pub const C_INODE_MAP_SET: u32 = 0x3031_00A0;
pub const C_INODE_MAP_TEAR: u32 = 0x3031_00A1;
pub const C_APPLY_WRITE_LIST: u32 = 0x3031_00A2;
pub const C_APPLY_CRASH_WRITES: u32 = 0x3031_00A3;
pub const C_APPLY_LYING_CORRUPT: u32 = 0x3031_00A4;
pub const C_APPLY_DIR_LIST: u32 = 0x3031_00A5;
pub const C_DISK_WRITE_SECTOR: u32 = 0x3031_00A6;
pub const C_DISK_FSYNC_FILE: u32 = 0x3031_00A7;
pub const C_DISK_CLOSE_FD: u32 = 0x3031_00A8;
pub const C_DISK_RENAME: u32 = 0x3031_00A9;
pub const C_DISK_FSYNC_DIR: u32 = 0x3031_00AA;
pub const C_DISK_LOG_FAULT: u32 = 0x3031_00AB;
pub const C_SPONTANEOUS_FLUSH_REL: u32 = 0x3031_00AC;
pub const C_CRASH_STEP: u32 = 0x3031_00AD;

// DiskOpTag enum + C_POSIX_DISK_HANDLER
pub const TY_DISK_OP_TAG: u32 = 0x3031_00B0;
pub const C_IS_DISK_OP_TAG: u32 = 0x3031_00B1;
pub const C_ABS_DISK_OP_TAG: u32 = 0x3031_00B2;
pub const C_REP_DISK_OP_TAG: u32 = 0x3031_00B3;
pub const C_OP_FS_WRITE: u32 = 0x3031_00B4;
pub const C_OP_SPONT_FLUSH: u32 = 0x3031_00B5;
pub const C_OP_FS_FSYNC_FILE: u32 = 0x3031_00B6;
pub const C_OP_FS_CLOSE: u32 = 0x3031_00B7;
pub const C_OP_FS_RENAME: u32 = 0x3031_00B8;
pub const C_OP_FS_FSYNC_DIR: u32 = 0x3031_00B9;
pub const C_OP_LOG_FAULT: u32 = 0x3031_00BA;
pub const C_OP_CRASH: u32 = 0x3031_00BB;
pub const C_POSIX_DISK_HANDLER: u32 = 0x3031_00BC;

// Record framing, domain tag `"WRELA-V2-DISK-BLK\0"`, `verify_disk_blk`, recovery
pub const C_TAG_DISK_BLK: u32 = 0x3031_00C0;
pub const C_MAGIC_WLOG: u32 = 0x3031_00C1;
pub const C_LE4_TO_BYTES: u32 = 0x3031_00C2;
pub const C_BYTES_TO_LE4: u32 = 0x3031_00C3;
pub const C_LE8_TO_BYTES: u32 = 0x3031_00C4;
pub const C_BYTES_TO_LE8: u32 = 0x3031_00C5;
pub const C_DISK_BLK_BODY: u32 = 0x3031_00C6;
pub const C_DISK_BLK_PREIMAGE: u32 = 0x3031_00C7;
pub const C_DISK_BLK_FRAME: u32 = 0x3031_00C8;
pub const C_ENCODE_DISK_BLK: u32 = 0x3031_00C9;
pub const C_PARSE_DISK_BLK: u32 = 0x3031_00CA;
pub const C_VERIFY_DISK_BLK: u32 = 0x3031_00CB;
pub const C_EV_MISSING: u32 = 0x3031_00CC;
pub const C_EV_EMPTY: u32 = 0x3031_00CD;
pub const C_EV_CORRUPT: u32 = 0x3031_00CE;
pub const C_EV_WAL_TORN: u32 = 0x3031_00CF;
pub const C_EV_WAL_SEQ: u32 = 0x3031_00D0;
pub const C_RECOVERY_LOAD: u32 = 0x3031_00D1;
pub const C_RECOVERY_LOAD_VAL: u32 = 0x3031_00D2;
pub const C_RECOVERY_LOAD_DISK: u32 = 0x3031_00D3;
pub const C_WAL_SCAN: u32 = 0x3031_00D4;
pub const C_WAL_RECOVER: u32 = 0x3031_00D5;

// Protocol predicates & concrete protocol states (`0x3031_00E0..0x3031_00EF`)
pub const C_DURABLE_ON_ACK: u32 = 0x3031_00E0;
pub const C_ATOMIC_WRITE_INV: u32 = 0x3031_00E1;
pub const C_ATOMIC_WRITE_D1: u32 = 0x3031_00E2;
pub const C_ATOMIC_WRITE_D2: u32 = 0x3031_00E3;
pub const C_ATOMIC_WRITE_D3: u32 = 0x3031_00E4;
pub const C_ATOMIC_WRITE_D4: u32 = 0x3031_00E5;
pub const C_ATOMIC_WRITE_D5: u32 = 0x3031_00E6;
pub const C_BUGGY_OMIT_DIR_FSYNC: u32 = 0x3031_00E7;
pub const C_BUGGY_OMIT_FILE_FSYNC: u32 = 0x3031_00E8;
pub const C_BUGGY_INPLACE_WRITE: u32 = 0x3031_00E9;

/// Complete list of every type and constant ID claimed in `0x3031_xxxx`.
pub fn posix_disk_claimed_ids() -> &'static [u32] {
    &[
        C_LIST_MEM,
        C_LIST_FILTER,
        C_LIST_HEAD_OPT,
        C_LIST_HEAD_OR,
        C_LIST_TAIL,
        C_LIST_REPLICATE,
        C_LIST_TAKE,
        C_LIST_DROP,
        C_LIST_NTH_OR,
        C_LIST_SET_AT,
        C_TABULATE_FROM,
        C_SUBSET_REORDER,
        C_COLLISION_FREE_ON,
        TY_DIGEST128,
        C_IS_DIGEST128_REP,
        C_ABS_DIGEST128,
        C_REP_DIGEST128,
        C_DIGEST128_ZERO,
        TY_SECTOR512,
        C_ABS_SECTOR512,
        C_REP_SECTOR512,
        C_MK_SECTOR512,
        C_SEC512_BYTE,
        C_SECTOR512_ZERO,
        C_TEAR_SECTOR512,
        C_SECTOR512_TO_BYTES,
        C_BYTES_TO_SECTOR512,
        TY_SECTOR4K,
        C_ABS_SECTOR4K,
        C_REP_SECTOR4K,
        C_MK_SECTOR4K,
        C_SEC4K_SUB,
        C_SECTOR4K_ZERO,
        C_TEAR_SECTOR4K,
        C_CORRUPT_SECTOR,
        C_SECTOR4K_TO_BYTES,
        C_BYTES_TO_SECTOR4K,
        TY_FAIL_EVENT,
        C_ABS_FAIL_EVENT,
        C_REP_FAIL_EVENT,
        C_MK_FAIL_EVENT,
        C_FAIL_STEP_IDX,
        C_FAIL_REQ_TAG,
        C_FAIL_ERR_CODE,
        C_FAIL_RAW_REPLY,
        TY_FD_TARGET,
        C_ABS_FD_TARGET,
        C_REP_FD_TARGET,
        C_MK_FD_TARGET,
        C_FD_TARGET_SUM,
        C_FD_FILE,
        C_FD_DIR,
        C_FD_CASE,
        TY_POSIX_DISK,
        C_ABS_POSIX_DISK,
        C_REP_POSIX_DISK,
        C_MK_POSIX_DISK,
        C_DISK_INODES,
        C_DISK_DURABLE_INODES,
        C_DISK_DIRTY_WRITES,
        C_DISK_DIR_ENTRIES,
        C_DISK_DURABLE_DIR,
        C_DISK_DIRTY_DIRS,
        C_DISK_OPEN_FDS,
        C_DISK_FAULT_LOG,
        TY_CRASH_SCHED,
        C_ABS_CRASH_SCHED,
        C_REP_CRASH_SCHED,
        C_MK_CRASH_SCHED,
        C_SCHED_WRITES,
        C_SCHED_SUB_MASK,
        C_SCHED_TEAR_IDX,
        C_SCHED_BYTE_CUT,
        C_SCHED_DIRS,
        C_SCHED_LYING_CORRUPT,
        C_HONEST_DRIVE,
        C_INODE_MAP_SET,
        C_INODE_MAP_TEAR,
        C_APPLY_WRITE_LIST,
        C_APPLY_CRASH_WRITES,
        C_APPLY_LYING_CORRUPT,
        C_APPLY_DIR_LIST,
        C_DISK_WRITE_SECTOR,
        C_DISK_FSYNC_FILE,
        C_DISK_CLOSE_FD,
        C_DISK_RENAME,
        C_DISK_FSYNC_DIR,
        C_DISK_LOG_FAULT,
        C_SPONTANEOUS_FLUSH_REL,
        C_CRASH_STEP,
        TY_DISK_OP_TAG,
        C_IS_DISK_OP_TAG,
        C_ABS_DISK_OP_TAG,
        C_REP_DISK_OP_TAG,
        C_OP_FS_WRITE,
        C_OP_SPONT_FLUSH,
        C_OP_FS_FSYNC_FILE,
        C_OP_FS_CLOSE,
        C_OP_FS_RENAME,
        C_OP_FS_FSYNC_DIR,
        C_OP_LOG_FAULT,
        C_OP_CRASH,
        C_POSIX_DISK_HANDLER,
        C_TAG_DISK_BLK,
        C_MAGIC_WLOG,
        C_LE4_TO_BYTES,
        C_BYTES_TO_LE4,
        C_LE8_TO_BYTES,
        C_BYTES_TO_LE8,
        C_DISK_BLK_BODY,
        C_DISK_BLK_PREIMAGE,
        C_DISK_BLK_FRAME,
        C_ENCODE_DISK_BLK,
        C_PARSE_DISK_BLK,
        C_VERIFY_DISK_BLK,
        C_EV_MISSING,
        C_EV_EMPTY,
        C_EV_CORRUPT,
        C_EV_WAL_TORN,
        C_EV_WAL_SEQ,
        C_RECOVERY_LOAD,
        C_RECOVERY_LOAD_VAL,
        C_RECOVERY_LOAD_DISK,
        C_WAL_SCAN,
        C_WAL_RECOVER,
        C_DURABLE_ON_ACK,
        C_ATOMIC_WRITE_INV,
        C_ATOMIC_WRITE_D1,
        C_ATOMIC_WRITE_D2,
        C_ATOMIC_WRITE_D3,
        C_ATOMIC_WRITE_D4,
        C_ATOMIC_WRITE_D5,
        C_BUGGY_OMIT_DIR_FSYNC,
        C_BUGGY_OMIT_FILE_FSYNC,
        C_BUGGY_INPLACE_WRITE,
    ]
}

// ============================================================================
// Admitted Hash Catalog
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PosixDiskHashes {
    pub bv: BvTheoryHashes,

    // List & collision-free definitions and laws
    pub list_mem_def: Hash,
    pub list_mem_unfold: Hash,
    pub list_mem_nil: Hash,
    pub list_mem_cons: Hash,
    pub list_mem_here: Hash,
    pub list_mem_there: Hash,
    pub list_mem_append: Hash,
    pub list_filter_def: Hash,
    pub list_filter_unfold: Hash,
    pub list_filter_nil: Hash,
    pub list_filter_cons: Hash,
    pub list_filter_mem: Hash,
    pub list_head_opt_def: Hash,
    pub list_head_opt_unfold: Hash,
    pub list_head_opt_nil: Hash,
    pub list_head_opt_cons: Hash,
    pub list_head_or_def: Hash,
    pub list_head_or_unfold: Hash,
    pub list_head_or_nil: Hash,
    pub list_head_or_cons: Hash,
    pub list_tail_def: Hash,
    pub list_tail_unfold: Hash,
    pub list_tail_nil: Hash,
    pub list_tail_cons: Hash,
    pub list_replicate_def: Hash,
    pub list_replicate_unfold: Hash,
    pub list_replicate_zero: Hash,
    pub list_replicate_suc: Hash,
    pub list_len_replicate: Hash,
    pub list_take_def: Hash,
    pub list_take_unfold: Hash,
    pub list_take_zero: Hash,
    pub list_take_suc_cons: Hash,
    pub list_take_append_len: Hash,
    pub list_drop_def: Hash,
    pub list_drop_unfold: Hash,
    pub list_drop_zero: Hash,
    pub list_drop_suc_cons: Hash,
    pub list_drop_append_len: Hash,
    pub list_append_assoc: Hash,
    pub list_append_nil_r: Hash,
    pub list_len_append: Hash,
    pub list_nth_or_def: Hash,
    pub list_nth_or_unfold: Hash,
    pub list_nth_or_zero_cons: Hash,
    pub list_nth_or_suc_cons: Hash,
    pub list_set_at_def: Hash,
    pub list_set_at_unfold: Hash,
    pub list_set_at_zero: Hash,
    pub list_set_at_suc: Hash,
    pub list_nth_set_at_zero: Hash,
    pub tabulate_from_def: Hash,
    pub tabulate_from_unfold: Hash,
    pub tabulate_from_zero: Hash,
    pub tabulate_from_suc: Hash,
    pub tabulate_from_len: Hash,
    pub tabulate_from_ext: Hash,
    pub tabulate_from_split: Hash,
    pub tabulate_list_nth_or: Hash,
    pub subset_reorder_def: Hash,
    pub subset_reorder_unfold: Hash,
    pub collision_free_on_def: Hash,
    pub collision_free_on_unfold: Hash,
    pub collision_free_on_neq: Hash,

    // Witnessed DefTypes
    pub is_digest128_rep_def: Hash,
    pub is_digest128_rep_unfold: Hash,
    pub digest128_bij: TypeBijectionHashes,
    pub digest128_len: Hash,
    pub digest128_zero_def: Hash,

    pub sector512_rec: RecordDefTypeHashes,
    pub sector512_zero_def: Hash,
    pub tear_sector512_def: Hash,
    pub tear_sector512_unfold: Hash,
    pub sector512_to_bytes_def: Hash,
    pub sector512_to_bytes_unfold: Hash,
    pub bytes_to_sector512_def: Hash,
    pub bytes_to_sector512_unfold: Hash,
    pub sector512_roundtrip_prefix: Hash,

    pub sector4k_rec: RecordDefTypeHashes,
    pub sector4k_zero_def: Hash,
    pub tear_sector4k_def: Hash,
    pub tear_sector4k_unfold: Hash,
    pub corrupt_sector_def: Hash,
    pub corrupt_sector_unfold: Hash,
    pub sector4k_to_bytes_def: Hash,
    pub sector4k_to_bytes_unfold: Hash,
    pub bytes_to_sector4k_def: Hash,
    pub bytes_to_sector4k_unfold: Hash,
    pub sector4k_roundtrip_prefix: Hash,

    pub fail_event_rec: RecordDefTypeHashes,

    pub fd_target_rec: RecordDefTypeHashes,
    pub fd_file_def: Hash,
    pub fd_file_unfold: Hash,
    pub fd_dir_def: Hash,
    pub fd_dir_unfold: Hash,
    pub fd_case_def: Hash,
    pub fd_case_unfold: Hash,
    pub fd_file_neq_dir: Hash,

    pub posix_disk_rec: RecordDefTypeHashes,
    pub crash_sched_rec: RecordDefTypeHashes,
    pub honest_drive_def: Hash,
    pub honest_drive_unfold: Hash,
    pub disk_op_tag_enum: EnumDefTypeHashes,

    // Transitions & handler
    pub inode_map_set_def: Hash,
    pub inode_map_set_unfold: Hash,
    pub inode_map_tear_def: Hash,
    pub inode_map_tear_unfold: Hash,
    pub apply_write_list_def: Hash,
    pub apply_write_list_unfold: Hash,
    pub apply_write_list_nil: Hash,
    pub apply_write_list_cons: Hash,
    pub apply_write_list_preserves_other: Hash,
    pub apply_crash_writes_def: Hash,
    pub apply_crash_writes_unfold: Hash,
    pub apply_crash_writes_nil: Hash,
    pub apply_crash_writes_cons: Hash,
    pub apply_crash_writes_preserves_other: Hash,
    pub apply_lying_corrupt_def: Hash,
    pub apply_lying_corrupt_unfold: Hash,
    pub apply_lying_corrupt_honest: Hash,
    pub apply_dir_list_def: Hash,
    pub apply_dir_list_unfold: Hash,
    pub apply_dir_list_nil: Hash,
    pub apply_dir_list_cons: Hash,
    pub apply_dir_list_preserves_other: Hash,
    pub apply_dir_list_binary_choice: Hash,

    pub disk_write_sector_def: Hash,
    pub disk_write_sector_unfold: Hash,
    pub disk_fsync_file_def: Hash,
    pub disk_fsync_file_unfold: Hash,
    pub disk_close_fd_def: Hash,
    pub disk_close_fd_unfold: Hash,
    pub disk_rename_def: Hash,
    pub disk_rename_unfold: Hash,
    pub disk_fsync_dir_def: Hash,
    pub disk_fsync_dir_unfold: Hash,
    pub disk_log_fault_def: Hash,
    pub disk_log_fault_unfold: Hash,
    pub spontaneous_flush_rel_def: Hash,
    pub spontaneous_flush_rel_unfold: Hash,
    pub crash_step_def: Hash,
    pub crash_step_unfold: Hash,
    pub posix_disk_handler_def: Hash,
    pub posix_disk_handler_unfold: Hash,

    // Isolation & crash laws
    pub fsync_file_preserves_dirty_dirs: Hash,
    pub fsync_file_preserves_durable_dir: Hash,
    pub fsync_file_clears_inode_dirty: Hash,
    pub fsync_dir_preserves_dirty_writes: Hash,
    pub fsync_dir_preserves_durable_inodes: Hash,
    pub crash_step_honest_preserves_clean_inode: Hash,
    pub crash_step_honest_preserves_clean_dir: Hash,

    // Record framing, verify_disk_blk & recovery
    pub tag_disk_blk_def: Hash,
    pub magic_wlog_def: Hash,
    pub magic_wlog_len: Hash,
    pub le4_to_bytes_def: Hash,
    pub le4_to_bytes_unfold: Hash,
    pub bytes_to_le4_def: Hash,
    pub bytes_to_le4_unfold: Hash,
    pub le4_bytes_roundtrip: Hash,
    pub le4_bytes_len: Hash,
    pub le8_to_bytes_def: Hash,
    pub le8_to_bytes_unfold: Hash,
    pub bytes_to_le8_def: Hash,
    pub bytes_to_le8_unfold: Hash,
    pub le8_bytes_roundtrip: Hash,
    pub le8_bytes_len: Hash,
    pub disk_blk_body_def: Hash,
    pub disk_blk_body_unfold: Hash,
    pub disk_blk_preimage_def: Hash,
    pub disk_blk_preimage_unfold: Hash,
    pub disk_blk_frame_def: Hash,
    pub disk_blk_frame_unfold: Hash,
    pub encode_disk_blk_def: Hash,
    pub encode_disk_blk_unfold: Hash,
    pub parse_disk_blk_def: Hash,
    pub parse_disk_blk_unfold: Hash,
    pub parse_disk_blk_frame: Hash,
    pub parse_disk_blk_nil: Hash,
    pub verify_disk_blk_def: Hash,
    pub verify_disk_blk_unfold: Hash,
    pub verify_disk_blk_encode: Hash,
    pub verify_disk_blk_corrupt_none: Hash,
    pub ev_missing_def: Hash,
    pub ev_empty_def: Hash,
    pub ev_corrupt_def: Hash,
    pub ev_wal_torn_def: Hash,
    pub ev_wal_seq_def: Hash,
    pub recovery_load_def: Hash,
    pub recovery_load_unfold: Hash,
    pub recovery_load_val_def: Hash,
    pub recovery_load_val_unfold: Hash,
    pub recovery_load_disk_def: Hash,
    pub recovery_load_disk_unfold: Hash,
    pub wal_scan_def: Hash,
    pub wal_scan_unfold: Hash,
    pub wal_scan_nil: Hash,
    pub wal_scan_cons: Hash,
    pub wal_recover_def: Hash,
    pub wal_recover_unfold: Hash,

    // Protocol defs
    pub durable_on_ack_def: Hash,
    pub durable_on_ack_unfold: Hash,
    pub atomic_write_inv_def: Hash,
    pub atomic_write_inv_unfold: Hash,
    pub atomic_write_d1_def: Hash,
    pub atomic_write_d1_unfold: Hash,
    pub atomic_write_d2_def: Hash,
    pub atomic_write_d2_unfold: Hash,
    pub atomic_write_d3_def: Hash,
    pub atomic_write_d3_unfold: Hash,
    pub atomic_write_d4_def: Hash,
    pub atomic_write_d4_unfold: Hash,
    pub atomic_write_d5_def: Hash,
    pub atomic_write_d5_unfold: Hash,
    pub buggy_omit_dir_fsync_def: Hash,
    pub buggy_omit_dir_fsync_unfold: Hash,
    pub buggy_omit_file_fsync_def: Hash,
    pub buggy_omit_file_fsync_unfold: Hash,
    pub buggy_inplace_write_def: Hash,
    pub buggy_inplace_write_unfold: Hash,

    // ========================================================================
    // Required Stage 6 Lock 3 §2.2 Admitted `0x07` Theorems & Negative Controls
    // ========================================================================
    pub atomic_write_protocol_durable_on_ack: Hash,
    pub wal_append_fsync_durable_on_ack: Hash,
    pub torn_sector_detected_fail_closed: Hash,
    pub wal_chain_corrupt_detected_fail_closed: Hash,

    // 3 Negative Controls (0 hypotheses!)
    pub omit_parent_dir_fsync_violates_durable_on_ack: Hash,
    pub omit_file_fsync_violates_atomic_write: Hash,
    pub inplace_overwrite_violates_atomic_write: Hash,
}

impl PosixDiskHashes {
    /// Returns every distinct `0x07` theorem hash explicitly cataloged in `posix_disk.rs`.
    pub fn posix_disk_theorem_hashes(&self) -> Vec<Hash> {
        let mut out = Vec::new();
        let mut push = |h: Hash| {
            if !out.contains(&h) {
                out.push(h);
            }
        };
        let push_bij = |push: &mut dyn FnMut(Hash), b: &TypeBijectionHashes| {
            push(b.abs_rep_fn);
            push(b.rep_abs_fn);
            push(b.abs_rep);
            push(b.rep_abs);
            push(b.rep_prop);
            push(b.rep_inj);
        };
        let push_rec = |push: &mut dyn FnMut(Hash), r: &RecordDefTypeHashes| {
            push_bij(push, &r.bij);
            push(r.mk_def);
            push(r.mk_unfold);
            for &h in &r.proj_defs {
                push(h);
            }
            for &h in &r.proj_unfolds {
                push(h);
            }
            for &h in &r.proj_mk {
                push(h);
            }
            push(r.surj);
            push(r.inj);
        };
        let push_enum = |push: &mut dyn FnMut(Hash), e: &EnumDefTypeHashes| {
            push(e.is_rep_def);
            push(e.is_rep_unfold);
            push_bij(push, &e.bij);
            for &h in &e.ctor_defs {
                push(h);
            }
            for &h in &e.rep_ctors {
                push(h);
            }
            for &(_, _, h) in &e.pairwise_neq {
                push(h);
            }
            push(e.exhaustiveness);
        };

        for h in [
            self.list_mem_def,
            self.list_mem_unfold,
            self.list_mem_nil,
            self.list_mem_cons,
            self.list_mem_here,
            self.list_mem_there,
            self.list_mem_append,
            self.list_filter_def,
            self.list_filter_unfold,
            self.list_filter_nil,
            self.list_filter_cons,
            self.list_filter_mem,
            self.list_head_opt_def,
            self.list_head_opt_unfold,
            self.list_head_opt_nil,
            self.list_head_opt_cons,
            self.list_head_or_def,
            self.list_head_or_unfold,
            self.list_head_or_nil,
            self.list_head_or_cons,
            self.list_tail_def,
            self.list_tail_unfold,
            self.list_tail_nil,
            self.list_tail_cons,
            self.list_replicate_def,
            self.list_replicate_unfold,
            self.list_replicate_zero,
            self.list_replicate_suc,
            self.list_len_replicate,
            self.list_take_def,
            self.list_take_unfold,
            self.list_take_zero,
            self.list_take_suc_cons,
            self.list_take_append_len,
            self.list_drop_def,
            self.list_drop_unfold,
            self.list_drop_zero,
            self.list_drop_suc_cons,
            self.list_drop_append_len,
            self.list_append_assoc,
            self.list_append_nil_r,
            self.list_len_append,
            self.list_nth_or_def,
            self.list_nth_or_unfold,
            self.list_nth_or_zero_cons,
            self.list_nth_or_suc_cons,
            self.list_set_at_def,
            self.list_set_at_unfold,
            self.list_set_at_zero,
            self.list_set_at_suc,
            self.list_nth_set_at_zero,
            self.tabulate_from_def,
            self.tabulate_from_unfold,
            self.tabulate_from_zero,
            self.tabulate_from_suc,
            self.tabulate_from_len,
            self.tabulate_from_ext,
            self.tabulate_from_split,
            self.tabulate_list_nth_or,
            self.subset_reorder_def,
            self.subset_reorder_unfold,
            self.collision_free_on_def,
            self.collision_free_on_unfold,
            self.collision_free_on_neq,
            self.is_digest128_rep_def,
            self.is_digest128_rep_unfold,
            self.digest128_len,
            self.digest128_zero_def,
        ] {
            push(h);
        }
        push_bij(&mut push, &self.digest128_bij);
        push_rec(&mut push, &self.sector512_rec);
        for h in [
            self.sector512_zero_def,
            self.tear_sector512_def,
            self.tear_sector512_unfold,
            self.sector512_to_bytes_def,
            self.sector512_to_bytes_unfold,
            self.bytes_to_sector512_def,
            self.bytes_to_sector512_unfold,
            self.sector512_roundtrip_prefix,
        ] {
            push(h);
        }
        push_rec(&mut push, &self.sector4k_rec);
        for h in [
            self.sector4k_zero_def,
            self.tear_sector4k_def,
            self.tear_sector4k_unfold,
            self.corrupt_sector_def,
            self.corrupt_sector_unfold,
            self.sector4k_to_bytes_def,
            self.sector4k_to_bytes_unfold,
            self.bytes_to_sector4k_def,
            self.bytes_to_sector4k_unfold,
            self.sector4k_roundtrip_prefix,
        ] {
            push(h);
        }
        push_rec(&mut push, &self.fail_event_rec);
        push_rec(&mut push, &self.fd_target_rec);
        for h in [
            self.fd_file_def,
            self.fd_file_unfold,
            self.fd_dir_def,
            self.fd_dir_unfold,
            self.fd_case_def,
            self.fd_case_unfold,
            self.fd_file_neq_dir,
        ] {
            push(h);
        }
        push_rec(&mut push, &self.posix_disk_rec);
        push_rec(&mut push, &self.crash_sched_rec);
        push(self.honest_drive_def);
        push(self.honest_drive_unfold);
        push_enum(&mut push, &self.disk_op_tag_enum);

        for h in [
            self.inode_map_set_def,
            self.inode_map_set_unfold,
            self.inode_map_tear_def,
            self.inode_map_tear_unfold,
            self.apply_write_list_def,
            self.apply_write_list_unfold,
            self.apply_write_list_nil,
            self.apply_write_list_cons,
            self.apply_write_list_preserves_other,
            self.apply_crash_writes_def,
            self.apply_crash_writes_unfold,
            self.apply_crash_writes_nil,
            self.apply_crash_writes_cons,
            self.apply_crash_writes_preserves_other,
            self.apply_lying_corrupt_def,
            self.apply_lying_corrupt_unfold,
            self.apply_lying_corrupt_honest,
            self.apply_dir_list_def,
            self.apply_dir_list_unfold,
            self.apply_dir_list_nil,
            self.apply_dir_list_cons,
            self.apply_dir_list_preserves_other,
            self.apply_dir_list_binary_choice,
            self.disk_write_sector_def,
            self.disk_write_sector_unfold,
            self.disk_fsync_file_def,
            self.disk_fsync_file_unfold,
            self.disk_close_fd_def,
            self.disk_close_fd_unfold,
            self.disk_rename_def,
            self.disk_rename_unfold,
            self.disk_fsync_dir_def,
            self.disk_fsync_dir_unfold,
            self.disk_log_fault_def,
            self.disk_log_fault_unfold,
            self.spontaneous_flush_rel_def,
            self.spontaneous_flush_rel_unfold,
            self.crash_step_def,
            self.crash_step_unfold,
            self.posix_disk_handler_def,
            self.posix_disk_handler_unfold,
            self.fsync_file_preserves_dirty_dirs,
            self.fsync_file_preserves_durable_dir,
            self.fsync_file_clears_inode_dirty,
            self.fsync_dir_preserves_dirty_writes,
            self.fsync_dir_preserves_durable_inodes,
            self.crash_step_honest_preserves_clean_inode,
            self.crash_step_honest_preserves_clean_dir,
            self.tag_disk_blk_def,
            self.magic_wlog_def,
            self.magic_wlog_len,
            self.le4_to_bytes_def,
            self.le4_to_bytes_unfold,
            self.bytes_to_le4_def,
            self.bytes_to_le4_unfold,
            self.le4_bytes_roundtrip,
            self.le4_bytes_len,
            self.le8_to_bytes_def,
            self.le8_to_bytes_unfold,
            self.bytes_to_le8_def,
            self.bytes_to_le8_unfold,
            self.le8_bytes_roundtrip,
            self.le8_bytes_len,
            self.disk_blk_body_def,
            self.disk_blk_body_unfold,
            self.disk_blk_preimage_def,
            self.disk_blk_preimage_unfold,
            self.disk_blk_frame_def,
            self.disk_blk_frame_unfold,
            self.encode_disk_blk_def,
            self.encode_disk_blk_unfold,
            self.parse_disk_blk_def,
            self.parse_disk_blk_unfold,
            self.parse_disk_blk_frame,
            self.parse_disk_blk_nil,
            self.verify_disk_blk_def,
            self.verify_disk_blk_unfold,
            self.verify_disk_blk_encode,
            self.verify_disk_blk_corrupt_none,
            self.ev_missing_def,
            self.ev_empty_def,
            self.ev_corrupt_def,
            self.ev_wal_torn_def,
            self.ev_wal_seq_def,
            self.recovery_load_def,
            self.recovery_load_unfold,
            self.recovery_load_val_def,
            self.recovery_load_val_unfold,
            self.recovery_load_disk_def,
            self.recovery_load_disk_unfold,
            self.wal_scan_def,
            self.wal_scan_unfold,
            self.wal_scan_nil,
            self.wal_scan_cons,
            self.wal_recover_def,
            self.wal_recover_unfold,
            self.durable_on_ack_def,
            self.durable_on_ack_unfold,
            self.atomic_write_inv_def,
            self.atomic_write_inv_unfold,
            self.atomic_write_d1_def,
            self.atomic_write_d1_unfold,
            self.atomic_write_d2_def,
            self.atomic_write_d2_unfold,
            self.atomic_write_d3_def,
            self.atomic_write_d3_unfold,
            self.atomic_write_d4_def,
            self.atomic_write_d4_unfold,
            self.atomic_write_d5_def,
            self.atomic_write_d5_unfold,
            self.buggy_omit_dir_fsync_def,
            self.buggy_omit_dir_fsync_unfold,
            self.buggy_omit_file_fsync_def,
            self.buggy_omit_file_fsync_unfold,
            self.buggy_inplace_write_def,
            self.buggy_inplace_write_unfold,
            self.atomic_write_protocol_durable_on_ack,
            self.wal_append_fsync_durable_on_ack,
            self.torn_sector_detected_fail_closed,
            self.wal_chain_corrupt_detected_fail_closed,
            self.omit_parent_dir_fsync_violates_durable_on_ack,
            self.omit_file_fsync_violates_atomic_write,
            self.inplace_overwrite_violates_atomic_write,
        ] {
            push(h);
        }
        out
    }

    /// Returns the 7 primary Lock 3 §2.2 headline theorem & negative-control hashes.
    pub fn headline_theorem_hashes(&self) -> [(&'static str, Hash); 7] {
        [
            (
                "atomic_write_protocol_durable_on_ack",
                self.atomic_write_protocol_durable_on_ack,
            ),
            (
                "wal_append_fsync_durable_on_ack",
                self.wal_append_fsync_durable_on_ack,
            ),
            (
                "torn_sector_detected_fail_closed",
                self.torn_sector_detected_fail_closed,
            ),
            (
                "wal_chain_corrupt_detected_fail_closed",
                self.wal_chain_corrupt_detected_fail_closed,
            ),
            (
                "omit_parent_dir_fsync_violates_durable_on_ack",
                self.omit_parent_dir_fsync_violates_durable_on_ack,
            ),
            (
                "omit_file_fsync_violates_atomic_write",
                self.omit_file_fsync_violates_atomic_write,
            ),
            (
                "inplace_overwrite_violates_atomic_write",
                self.inplace_overwrite_violates_atomic_write,
            ),
        ]
    }
}

// ============================================================================
// Type & Term Constructors
// ============================================================================

pub fn ty_bytes(a: &mut HolArena) -> TypeId {
    let b8 = ty_bv8(a);
    ty_list(a, b8)
}

pub fn ty_digest128(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_DIGEST128, Vec::new())
}

pub fn ty_sector512(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_SECTOR512, Vec::new())
}

pub fn ty_sector4k(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_SECTOR4K, Vec::new())
}

pub fn ty_fail_event(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_FAIL_EVENT, Vec::new())
}

pub fn ty_fd_target(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_FD_TARGET, Vec::new())
}

pub fn ty_posix_disk(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_POSIX_DISK, Vec::new())
}

pub fn ty_crash_sched(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_CRASH_SCHED, Vec::new())
}

pub fn ty_disk_op_tag(a: &mut HolArena) -> TypeId {
    a.ty_app(TY_DISK_OP_TAG, Vec::new())
}

pub fn ty_hash_fn(a: &mut HolArena) -> TypeId {
    let bs = ty_bytes(a);
    let d128 = ty_digest128(a);
    a.ty_fun(bs, d128)
}

pub fn ty_dirty_write(a: &mut HolArena) -> TypeId {
    let nat = ty_nat(a);
    let s4k = ty_sector4k(a);
    let p1 = ty_pair(a, nat, s4k);
    ty_pair(a, nat, p1)
}

pub fn ty_dir_key(a: &mut HolArena) -> TypeId {
    let nat = ty_nat(a);
    let bs = ty_bytes(a);
    ty_pair(a, nat, bs)
}

pub fn ty_dirty_dir(a: &mut HolArena) -> TypeId {
    let nat = ty_nat(a);
    let bs = ty_bytes(a);
    let opt_ino = ty_option(a, nat);
    let p1 = ty_pair(a, bs, opt_ino);
    ty_pair(a, nat, p1)
}

pub fn ty_inode_map(a: &mut HolArena) -> TypeId {
    let nat = ty_nat(a);
    let s4k = ty_sector4k(a);
    let ls = ty_list(a, s4k);
    a.ty_fun(nat, ls)
}

pub fn ty_dir_map(a: &mut HolArena) -> TypeId {
    let dk = ty_dir_key(a);
    let nat = ty_nat(a);
    let opt_ino = ty_option(a, nat);
    a.ty_fun(dk, opt_ino)
}

pub fn ty_fd_map(a: &mut HolArena) -> TypeId {
    let u32_t = ty_bv32(a);
    let fdt = ty_fd_target(a);
    let opt_fdt = ty_option(a, fdt);
    a.ty_fun(u32_t, opt_fdt)
}

pub fn ty_parsed_blk(a: &mut HolArena) -> TypeId {
    let u64_t = ty_bv64(a);
    let d128 = ty_digest128(a);
    let bs = ty_bytes(a);
    let p3 = ty_pair(a, bs, d128);
    let p2 = ty_pair(a, d128, p3);
    let p1 = ty_pair(a, u64_t, p2);
    ty_pair(a, u64_t, p1)
}

pub fn ty_verified_blk(a: &mut HolArena) -> TypeId {
    let u64_t = ty_bv64(a);
    let bs = ty_bytes(a);
    let p1 = ty_pair(a, u64_t, bs);
    ty_pair(a, u64_t, p1)
}

pub fn ty_fd_file_payload(a: &mut HolArena) -> TypeId {
    let nat = ty_nat(a);
    let u32_t = ty_bv32(a);
    let p1 = ty_pair(a, nat, u32_t);
    ty_pair(a, nat, p1)
}

pub fn ty_fd_target_rep(a: &mut HolArena) -> TypeId {
    let fp = ty_fd_file_payload(a);
    let nat = ty_nat(a);
    ty_sum(a, fp, nat)
}

pub fn mk_bv8_one(a: &mut HolArena) -> TermId {
    a.mk_const0(C_BV8_ONE)
}

pub fn mk_bv64_zero(a: &mut HolArena) -> TermId {
    a.mk_const0(C_BV64_ZERO)
}

pub fn mk_bv64_one(a: &mut HolArena) -> TermId {
    a.mk_const0(C_BV64_ONE)
}

pub fn mk_bv64_add(a: &mut HolArena, x: TermId, y: TermId) -> TermId {
    let c = a.mk_const0(C_BV64_ADD);
    mk_app2(a, c, x, y)
}

pub fn mk_list_mem(a: &mut HolArena, elem: TypeId, x: TermId, xs: TermId) -> TermId {
    let c = a.mk_const(C_LIST_MEM, vec![elem]);
    mk_app2(a, c, x, xs)
}

pub fn mk_list_filter(a: &mut HolArena, elem: TypeId, p: TermId, xs: TermId) -> TermId {
    let c = a.mk_const(C_LIST_FILTER, vec![elem]);
    mk_app2(a, c, p, xs)
}

pub fn mk_list_head_opt(a: &mut HolArena, elem: TypeId, xs: TermId) -> TermId {
    let c = a.mk_const(C_LIST_HEAD_OPT, vec![elem]);
    a.mk_app(c, xs)
}

pub fn mk_list_head_or(a: &mut HolArena, elem: TypeId, def: TermId, xs: TermId) -> TermId {
    let c = a.mk_const(C_LIST_HEAD_OR, vec![elem]);
    mk_app2(a, c, def, xs)
}

pub fn mk_list_tail(a: &mut HolArena, elem: TypeId, xs: TermId) -> TermId {
    let c = a.mk_const(C_LIST_TAIL, vec![elem]);
    a.mk_app(c, xs)
}

pub fn mk_list_replicate(a: &mut HolArena, elem: TypeId, n: TermId, x: TermId) -> TermId {
    let c = a.mk_const(C_LIST_REPLICATE, vec![elem]);
    mk_app2(a, c, n, x)
}

pub fn mk_list_take(a: &mut HolArena, elem: TypeId, n: TermId, xs: TermId) -> TermId {
    let c = a.mk_const(C_LIST_TAKE, vec![elem]);
    mk_app2(a, c, n, xs)
}

pub fn mk_list_drop(a: &mut HolArena, elem: TypeId, n: TermId, xs: TermId) -> TermId {
    let c = a.mk_const(C_LIST_DROP, vec![elem]);
    mk_app2(a, c, n, xs)
}

pub fn mk_list_nth_or(
    a: &mut HolArena,
    elem: TypeId,
    def: TermId,
    idx: TermId,
    xs: TermId,
) -> TermId {
    let c = a.mk_const(C_LIST_NTH_OR, vec![elem]);
    mk_app3(a, c, def, idx, xs)
}

pub fn mk_list_set_at(
    a: &mut HolArena,
    elem: TypeId,
    def: TermId,
    idx: TermId,
    val: TermId,
    xs: TermId,
) -> TermId {
    let c = a.mk_const(C_LIST_SET_AT, vec![elem]);
    mk_app_many(a, c, &[def, idx, val, xs])
}

pub fn mk_tabulate_from(
    a: &mut HolArena,
    elem: TypeId,
    start: TermId,
    len: TermId,
    f: TermId,
) -> TermId {
    let c = a.mk_const(C_TABULATE_FROM, vec![elem]);
    mk_app3(a, c, start, len, f)
}

pub fn mk_subset_reorder(a: &mut HolArena, elem: TypeId, xs: TermId, ys: TermId) -> TermId {
    let c = a.mk_const(C_SUBSET_REORDER, vec![elem]);
    mk_app2(a, c, xs, ys)
}

pub fn mk_collision_free_on(a: &mut HolArena, h: TermId, seen: TermId) -> TermId {
    let c = a.mk_const0(C_COLLISION_FREE_ON);
    mk_app2(a, c, h, seen)
}

pub fn mk_abs_digest128(a: &mut HolArena, bs: TermId) -> TermId {
    let c = a.mk_const0(C_ABS_DIGEST128);
    a.mk_app(c, bs)
}

pub fn mk_rep_digest128(a: &mut HolArena, d: TermId) -> TermId {
    let c = a.mk_const0(C_REP_DIGEST128);
    a.mk_app(c, d)
}

pub fn mk_digest128_zero(a: &mut HolArena) -> TermId {
    a.mk_const0(C_DIGEST128_ZERO)
}

pub fn mk_sector512(a: &mut HolArena, f: TermId) -> TermId {
    let c = a.mk_const0(C_MK_SECTOR512);
    a.mk_app(c, f)
}

pub fn mk_sec512_byte(a: &mut HolArena, s: TermId, i: TermId) -> TermId {
    let c = a.mk_const0(C_SEC512_BYTE);
    mk_app2(a, c, s, i)
}

pub fn mk_sector512_zero(a: &mut HolArena) -> TermId {
    a.mk_const0(C_SECTOR512_ZERO)
}

pub fn mk_tear_sector512(
    a: &mut HolArena,
    old512: TermId,
    new512: TermId,
    cut: TermId,
) -> TermId {
    let c = a.mk_const0(C_TEAR_SECTOR512);
    mk_app3(a, c, old512, new512, cut)
}

pub fn mk_sector512_to_bytes(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_SECTOR512_TO_BYTES);
    a.mk_app(c, s)
}

pub fn mk_bytes_to_sector512(a: &mut HolArena, bs: TermId) -> TermId {
    let c = a.mk_const0(C_BYTES_TO_SECTOR512);
    a.mk_app(c, bs)
}

pub fn mk_sector4k(a: &mut HolArena, f: TermId) -> TermId {
    let c = a.mk_const0(C_MK_SECTOR4K);
    a.mk_app(c, f)
}

pub fn mk_sec4k_sub(a: &mut HolArena, s: TermId, k: TermId) -> TermId {
    let c = a.mk_const0(C_SEC4K_SUB);
    mk_app2(a, c, s, k)
}

pub fn mk_sector4k_zero(a: &mut HolArena) -> TermId {
    a.mk_const0(C_SECTOR4K_ZERO)
}

pub fn mk_tear_sector4k(
    a: &mut HolArena,
    old4k: TermId,
    new4k: TermId,
    sub_mask: TermId,
    tear_idx: TermId,
    cut: TermId,
) -> TermId {
    let c = a.mk_const0(C_TEAR_SECTOR4K);
    mk_app_many(a, c, &[old4k, new4k, sub_mask, tear_idx, cut])
}

pub fn mk_corrupt_sector(a: &mut HolArena, orig: TermId, corrupt: TermId) -> TermId {
    let c = a.mk_const0(C_CORRUPT_SECTOR);
    mk_app2(a, c, orig, corrupt)
}

pub fn mk_sector4k_to_bytes(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_SECTOR4K_TO_BYTES);
    a.mk_app(c, s)
}

pub fn mk_bytes_to_sector4k(a: &mut HolArena, bs: TermId) -> TermId {
    let c = a.mk_const0(C_BYTES_TO_SECTOR4K);
    a.mk_app(c, bs)
}

pub fn mk_fail_event(
    a: &mut HolArena,
    step_idx: TermId,
    req_tag: TermId,
    err_code: TermId,
    raw_reply: TermId,
) -> TermId {
    let c = a.mk_const0(C_MK_FAIL_EVENT);
    mk_app_many(a, c, &[step_idx, req_tag, err_code, raw_reply])
}

pub fn mk_fd_file(a: &mut HolArena, ino: TermId, pos: TermId, flags: TermId) -> TermId {
    let c = a.mk_const0(C_FD_FILE);
    mk_app3(a, c, ino, pos, flags)
}

pub fn mk_fd_dir(a: &mut HolArena, dir: TermId) -> TermId {
    let c = a.mk_const0(C_FD_DIR);
    a.mk_app(c, dir)
}

#[allow(clippy::too_many_arguments)]
pub fn mk_posix_disk(
    a: &mut HolArena,
    inodes: TermId,
    durable_inodes: TermId,
    dirty_writes: TermId,
    dir_entries: TermId,
    durable_dir: TermId,
    dirty_dirs: TermId,
    open_fds: TermId,
    fault_log: TermId,
) -> TermId {
    let c = a.mk_const0(C_MK_POSIX_DISK);
    mk_app_many(
        a,
        c,
        &[
            inodes,
            durable_inodes,
            dirty_writes,
            dir_entries,
            durable_dir,
            dirty_dirs,
            open_fds,
            fault_log,
        ],
    )
}

pub fn mk_disk_inodes(a: &mut HolArena, d: TermId) -> TermId {
    let c = a.mk_const0(C_DISK_INODES);
    a.mk_app(c, d)
}
pub fn mk_disk_durable_inodes(a: &mut HolArena, d: TermId) -> TermId {
    let c = a.mk_const0(C_DISK_DURABLE_INODES);
    a.mk_app(c, d)
}
pub fn mk_disk_dirty_writes(a: &mut HolArena, d: TermId) -> TermId {
    let c = a.mk_const0(C_DISK_DIRTY_WRITES);
    a.mk_app(c, d)
}
pub fn mk_disk_dir_entries(a: &mut HolArena, d: TermId) -> TermId {
    let c = a.mk_const0(C_DISK_DIR_ENTRIES);
    a.mk_app(c, d)
}
pub fn mk_disk_durable_dir(a: &mut HolArena, d: TermId) -> TermId {
    let c = a.mk_const0(C_DISK_DURABLE_DIR);
    a.mk_app(c, d)
}
pub fn mk_disk_dirty_dirs(a: &mut HolArena, d: TermId) -> TermId {
    let c = a.mk_const0(C_DISK_DIRTY_DIRS);
    a.mk_app(c, d)
}
pub fn mk_disk_open_fds(a: &mut HolArena, d: TermId) -> TermId {
    let c = a.mk_const0(C_DISK_OPEN_FDS);
    a.mk_app(c, d)
}
pub fn mk_disk_fault_log(a: &mut HolArena, d: TermId) -> TermId {
    let c = a.mk_const0(C_DISK_FAULT_LOG);
    a.mk_app(c, d)
}

#[allow(clippy::too_many_arguments)]
pub fn mk_crash_sched(
    a: &mut HolArena,
    writes: TermId,
    sub_mask: TermId,
    tear_idx: TermId,
    byte_cut: TermId,
    dirs: TermId,
    lying_corrupt: TermId,
) -> TermId {
    let c = a.mk_const0(C_MK_CRASH_SCHED);
    mk_app_many(
        a,
        c,
        &[writes, sub_mask, tear_idx, byte_cut, dirs, lying_corrupt],
    )
}

pub fn mk_sched_writes(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_SCHED_WRITES);
    a.mk_app(c, s)
}
pub fn mk_sched_sub_mask(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_SCHED_SUB_MASK);
    a.mk_app(c, s)
}
pub fn mk_sched_tear_idx(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_SCHED_TEAR_IDX);
    a.mk_app(c, s)
}
pub fn mk_sched_byte_cut(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_SCHED_BYTE_CUT);
    a.mk_app(c, s)
}
pub fn mk_sched_dirs(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_SCHED_DIRS);
    a.mk_app(c, s)
}
pub fn mk_sched_lying_corrupt(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_SCHED_LYING_CORRUPT);
    a.mk_app(c, s)
}
pub fn mk_honest_drive(a: &mut HolArena, s: TermId) -> TermId {
    let c = a.mk_const0(C_HONEST_DRIVE);
    a.mk_app(c, s)
}

pub fn mk_inode_map_set(a: &mut HolArena, m: TermId, w: TermId) -> TermId {
    let c = a.mk_const0(C_INODE_MAP_SET);
    mk_app2(a, c, m, w)
}
pub fn mk_inode_map_tear(a: &mut HolArena, sched: TermId, m: TermId, w: TermId) -> TermId {
    let c = a.mk_const0(C_INODE_MAP_TEAR);
    mk_app3(a, c, sched, m, w)
}
pub fn mk_apply_write_list(a: &mut HolArena, m: TermId, ws: TermId) -> TermId {
    let c = a.mk_const0(C_APPLY_WRITE_LIST);
    mk_app2(a, c, m, ws)
}
pub fn mk_apply_crash_writes(a: &mut HolArena, sched: TermId, m: TermId, ws: TermId) -> TermId {
    let c = a.mk_const0(C_APPLY_CRASH_WRITES);
    mk_app3(a, c, sched, m, ws)
}
pub fn mk_apply_lying_corrupt(a: &mut HolArena, sched: TermId, m: TermId) -> TermId {
    let c = a.mk_const0(C_APPLY_LYING_CORRUPT);
    mk_app2(a, c, sched, m)
}
pub fn mk_apply_dir_list(a: &mut HolArena, dm: TermId, ds: TermId) -> TermId {
    let c = a.mk_const0(C_APPLY_DIR_LIST);
    mk_app2(a, c, dm, ds)
}

pub fn mk_disk_write_sector(
    a: &mut HolArena,
    d: TermId,
    ino: TermId,
    sec_idx: TermId,
    sec4k: TermId,
) -> TermId {
    let c = a.mk_const0(C_DISK_WRITE_SECTOR);
    mk_app_many(a, c, &[d, ino, sec_idx, sec4k])
}
pub fn mk_disk_fsync_file(a: &mut HolArena, d: TermId, ino: TermId) -> TermId {
    let c = a.mk_const0(C_DISK_FSYNC_FILE);
    mk_app2(a, c, d, ino)
}
pub fn mk_disk_close_fd(a: &mut HolArena, d: TermId, fd: TermId) -> TermId {
    let c = a.mk_const0(C_DISK_CLOSE_FD);
    mk_app2(a, c, d, fd)
}
pub fn mk_disk_rename(
    a: &mut HolArena,
    d: TermId,
    od: TermId,
    on: TermId,
    nd: TermId,
    nn: TermId,
) -> TermId {
    let c = a.mk_const0(C_DISK_RENAME);
    mk_app_many(a, c, &[d, od, on, nd, nn])
}
pub fn mk_disk_fsync_dir(a: &mut HolArena, d: TermId, dir: TermId) -> TermId {
    let c = a.mk_const0(C_DISK_FSYNC_DIR);
    mk_app2(a, c, d, dir)
}
pub fn mk_disk_log_fault(a: &mut HolArena, d: TermId, ev: TermId) -> TermId {
    let c = a.mk_const0(C_DISK_LOG_FAULT);
    mk_app2(a, c, d, ev)
}
pub fn mk_spontaneous_flush_rel(a: &mut HolArena, d: TermId, d2: TermId) -> TermId {
    let c = a.mk_const0(C_SPONTANEOUS_FLUSH_REL);
    mk_app2(a, c, d, d2)
}
pub fn mk_crash_step(a: &mut HolArena, d: TermId, sched: TermId) -> TermId {
    let c = a.mk_const0(C_CRASH_STEP);
    mk_app2(a, c, d, sched)
}

pub fn mk_le4_to_bytes(a: &mut HolArena, t: TermId) -> TermId {
    let c = a.mk_const0(C_LE4_TO_BYTES);
    a.mk_app(c, t)
}
pub fn mk_bytes_to_le4(a: &mut HolArena, bs: TermId) -> TermId {
    let c = a.mk_const0(C_BYTES_TO_LE4);
    a.mk_app(c, bs)
}
pub fn mk_le8_to_bytes(a: &mut HolArena, t: TermId) -> TermId {
    let c = a.mk_const0(C_LE8_TO_BYTES);
    a.mk_app(c, t)
}
pub fn mk_bytes_to_le8(a: &mut HolArena, bs: TermId) -> TermId {
    let c = a.mk_const0(C_BYTES_TO_LE8);
    a.mk_app(c, bs)
}

pub fn mk_disk_blk_body(
    a: &mut HolArena,
    epoch: TermId,
    seq: TermId,
    prev: TermId,
    payload: TermId,
) -> TermId {
    let c = a.mk_const0(C_DISK_BLK_BODY);
    mk_app_many(a, c, &[epoch, seq, prev, payload])
}
pub fn mk_disk_blk_preimage(
    a: &mut HolArena,
    epoch: TermId,
    seq: TermId,
    prev: TermId,
    payload: TermId,
) -> TermId {
    let c = a.mk_const0(C_DISK_BLK_PREIMAGE);
    mk_app_many(a, c, &[epoch, seq, prev, payload])
}
pub fn mk_disk_blk_frame(
    a: &mut HolArena,
    epoch: TermId,
    seq: TermId,
    prev: TermId,
    payload: TermId,
    dig: TermId,
) -> TermId {
    let c = a.mk_const0(C_DISK_BLK_FRAME);
    mk_app_many(a, c, &[epoch, seq, prev, payload, dig])
}
pub fn mk_encode_disk_blk(
    a: &mut HolArena,
    h: TermId,
    epoch: TermId,
    seq: TermId,
    prev: TermId,
    payload: TermId,
) -> TermId {
    let c = a.mk_const0(C_ENCODE_DISK_BLK);
    mk_app_many(a, c, &[h, epoch, seq, prev, payload])
}
pub fn mk_parse_disk_blk(a: &mut HolArena, raw: TermId) -> TermId {
    let c = a.mk_const0(C_PARSE_DISK_BLK);
    a.mk_app(c, raw)
}
pub fn mk_verify_disk_blk(a: &mut HolArena, h: TermId, prev: TermId, raw: TermId) -> TermId {
    let c = a.mk_const0(C_VERIFY_DISK_BLK);
    mk_app3(a, c, h, prev, raw)
}
pub fn mk_recovery_load(
    a: &mut HolArena,
    h: TermId,
    prev: TermId,
    d: TermId,
    dir: TermId,
    name: TermId,
) -> TermId {
    let c = a.mk_const0(C_RECOVERY_LOAD);
    mk_app_many(a, c, &[h, prev, d, dir, name])
}
pub fn mk_recovery_load_val(
    a: &mut HolArena,
    h: TermId,
    prev: TermId,
    d: TermId,
    dir: TermId,
    name: TermId,
) -> TermId {
    let c = a.mk_const0(C_RECOVERY_LOAD_VAL);
    mk_app_many(a, c, &[h, prev, d, dir, name])
}
pub fn mk_recovery_load_disk(
    a: &mut HolArena,
    h: TermId,
    prev: TermId,
    d: TermId,
    dir: TermId,
    name: TermId,
) -> TermId {
    let c = a.mk_const0(C_RECOVERY_LOAD_DISK);
    mk_app_many(a, c, &[h, prev, d, dir, name])
}
pub fn mk_wal_scan(
    a: &mut HolArena,
    h: TermId,
    secs: TermId,
    prev: TermId,
    seq: TermId,
    d: TermId,
) -> TermId {
    let c = a.mk_const0(C_WAL_SCAN);
    mk_app_many(a, c, &[h, secs, prev, seq, d])
}
pub fn mk_wal_recover(
    a: &mut HolArena,
    h: TermId,
    prev: TermId,
    d: TermId,
    wal_ino: TermId,
) -> TermId {
    let c = a.mk_const0(C_WAL_RECOVER);
    mk_app_many(a, c, &[h, prev, d, wal_ino])
}

pub fn mk_durable_on_ack(
    a: &mut HolArena,
    h: TermId,
    prev: TermId,
    d: TermId,
    dir: TermId,
    name: TermId,
    expected: TermId,
) -> TermId {
    let c = a.mk_const0(C_DURABLE_ON_ACK);
    mk_app_many(a, c, &[h, prev, d, dir, name, expected])
}

#[allow(clippy::too_many_arguments)]
pub fn mk_atomic_write_inv(
    a: &mut HolArena,
    h: TermId,
    prev: TermId,
    d: TermId,
    dir: TermId,
    name: TermId,
    old_val: TermId,
    new_val: TermId,
) -> TermId {
    let c = a.mk_const0(C_ATOMIC_WRITE_INV);
    mk_app_many(a, c, &[h, prev, d, dir, name, old_val, new_val])
}

fn mk_byte_list_lit(a: &mut HolArena, bytes: &[u8]) -> TermId {
    let b8 = ty_bv8(a);
    let mut cur = mk_nil(a, b8);
    for &byte in bytes.iter().rev() {
        let n = mk_nat_numeral(a, byte as u128);
        let b = mk_bv8_of_nat(a, n);
        cur = mk_cons(a, b8, b, cur);
    }
    cur
}

// ============================================================================
// Signature Registration
// ============================================================================

pub fn register_posix_disk_sigs(a: &mut TheoryArena) {
    register_bv_sigs(a);

    let b = a.ty_bool();
    let nat = ty_nat(a);
    let u8_t = ty_bv8(a);
    let u32_t = ty_bv32(a);
    let u64_t = ty_bv64(a);
    let b4 = ty_byte4(a);
    let b8 = ty_byte8(a);
    let bs = ty_bytes(a);
    let tv0 = a.ty_var(0);
    let tv1 = a.ty_var(1);
    let l0 = ty_list(a, tv0);
    let o0 = ty_option(a, tv0);

    // List combinators (ty_arity = 1)
    let mem_ty = ty_fun_many(a, &[tv0, l0], b);
    let pred0 = a.ty_fun(tv0, b);
    let filter_ty = ty_fun_many(a, &[pred0, l0], l0);
    let head_opt_ty = a.ty_fun(l0, o0);
    let head_or_ty = ty_fun_many(a, &[tv0, l0], tv0);
    let tail_ty = a.ty_fun(l0, l0);
    let rep_ty = ty_fun_many(a, &[nat, tv0], l0);
    let take_ty = ty_fun_many(a, &[nat, l0], l0);
    let nth_or_ty = ty_fun_many(a, &[tv0, nat, l0], tv0);
    let set_at_ty = ty_fun_many(a, &[tv0, nat, tv0, l0], l0);
    let nat_to_0 = a.ty_fun(nat, tv0);
    let tab_ty = ty_fun_many(a, &[nat, nat, nat_to_0], l0);
    let sub_ty = ty_fun_many(a, &[l0, l0], b);

    for (cid, ty) in [
        (C_LIST_MEM, mem_ty),
        (C_LIST_FILTER, filter_ty),
        (C_LIST_HEAD_OPT, head_opt_ty),
        (C_LIST_HEAD_OR, head_or_ty),
        (C_LIST_TAIL, tail_ty),
        (C_LIST_REPLICATE, rep_ty),
        (C_LIST_TAKE, take_ty),
        (C_LIST_DROP, take_ty),
        (C_LIST_NTH_OR, nth_or_ty),
        (C_LIST_SET_AT, set_at_ty),
        (C_TABULATE_FROM, tab_ty),
        (C_SUBSET_REORDER, sub_ty),
    ] {
        a.consts.entry(cid).or_insert(ConstSig { ty_arity: 1, ty });
    }

    // Digest128
    a.type_arities.entry(TY_DIGEST128).or_insert(0);
    let d128 = ty_digest128(a);
    let h_ty = ty_hash_fn(a);
    let seen_ty = ty_list(a, bs);
    let cf_ty = ty_fun_many(a, &[h_ty, seen_ty], b);
    let is_d128_ty = a.ty_fun(bs, b);
    let abs_d128_ty = a.ty_fun(bs, d128);
    let rep_d128_ty = a.ty_fun(d128, bs);
    for (cid, ty) in [
        (C_COLLISION_FREE_ON, cf_ty),
        (C_IS_DIGEST128_REP, is_d128_ty),
        (C_ABS_DIGEST128, abs_d128_ty),
        (C_REP_DIGEST128, rep_d128_ty),
        (C_DIGEST128_ZERO, d128),
    ] {
        a.consts.entry(cid).or_insert(ConstSig { ty_arity: 0, ty });
    }

    // Sector512
    a.type_arities.entry(TY_SECTOR512).or_insert(0);
    let s512 = ty_sector512(a);
    let s512_fn = a.ty_fun(nat, u8_t);
    let abs_s512 = a.ty_fun(s512_fn, s512);
    let rep_s512 = a.ty_fun(s512, s512_fn);
    let tear512_ty = ty_fun_many(a, &[s512, s512, nat], s512);
    let s512_to_bs = a.ty_fun(s512, bs);
    let bs_to_s512 = a.ty_fun(bs, s512);
    for (cid, ty) in [
        (C_ABS_SECTOR512, abs_s512),
        (C_REP_SECTOR512, rep_s512),
        (C_MK_SECTOR512, abs_s512),
        (C_SEC512_BYTE, rep_s512),
        (C_SECTOR512_ZERO, s512),
        (C_TEAR_SECTOR512, tear512_ty),
        (C_SECTOR512_TO_BYTES, s512_to_bs),
        (C_BYTES_TO_SECTOR512, bs_to_s512),
    ] {
        a.consts.entry(cid).or_insert(ConstSig { ty_arity: 0, ty });
    }

    // Sector4K
    a.type_arities.entry(TY_SECTOR4K).or_insert(0);
    let s4k = ty_sector4k(a);
    let s4k_fn = a.ty_fun(nat, s512);
    let abs_s4k = a.ty_fun(s4k_fn, s4k);
    let rep_s4k = a.ty_fun(s4k, s4k_fn);
    let nat_b = a.ty_fun(nat, b);
    let tear4k_ty = ty_fun_many(a, &[s4k, s4k, nat_b, nat, nat], s4k);
    let corrupt_ty = ty_fun_many(a, &[s4k, s4k], b);
    let s4k_to_bs = a.ty_fun(s4k, bs);
    let bs_to_s4k = a.ty_fun(bs, s4k);
    for (cid, ty) in [
        (C_ABS_SECTOR4K, abs_s4k),
        (C_REP_SECTOR4K, rep_s4k),
        (C_MK_SECTOR4K, abs_s4k),
        (C_SEC4K_SUB, rep_s4k),
        (C_SECTOR4K_ZERO, s4k),
        (C_TEAR_SECTOR4K, tear4k_ty),
        (C_CORRUPT_SECTOR, corrupt_ty),
        (C_SECTOR4K_TO_BYTES, s4k_to_bs),
        (C_BYTES_TO_SECTOR4K, bs_to_s4k),
    ] {
        a.consts.entry(cid).or_insert(ConstSig { ty_arity: 0, ty });
    }

    // FailEvent
    a.type_arities.entry(TY_FAIL_EVENT).or_insert(0);
    let fe = ty_fail_event(a);
    let fe_rep = {
        let p2 = ty_pair(a, u32_t, bs);
        let p1 = ty_pair(a, u8_t, p2);
        ty_pair(a, u64_t, p1)
    };
    let abs_fe = a.ty_fun(fe_rep, fe);
    let rep_fe = a.ty_fun(fe, fe_rep);
    let mk_fe = ty_fun_many(a, &[u64_t, u8_t, u32_t, bs], fe);
    let fe_step = a.ty_fun(fe, u64_t);
    let fe_tag = a.ty_fun(fe, u8_t);
    let fe_err = a.ty_fun(fe, u32_t);
    let fe_raw = a.ty_fun(fe, bs);
    for (cid, ty) in [
        (C_ABS_FAIL_EVENT, abs_fe),
        (C_REP_FAIL_EVENT, rep_fe),
        (C_MK_FAIL_EVENT, mk_fe),
        (C_FAIL_STEP_IDX, fe_step),
        (C_FAIL_REQ_TAG, fe_tag),
        (C_FAIL_ERR_CODE, fe_err),
        (C_FAIL_RAW_REPLY, fe_raw),
    ] {
        a.consts.entry(cid).or_insert(ConstSig { ty_arity: 0, ty });
    }

    // FdTarget
    a.type_arities.entry(TY_FD_TARGET).or_insert(0);
    let fdt = ty_fd_target(a);
    let fdt_rep = ty_fd_target_rep(a);
    let abs_fdt = a.ty_fun(fdt_rep, fdt);
    let rep_fdt = a.ty_fun(fdt, fdt_rep);
    let fd_file_ty = ty_fun_many(a, &[nat, nat, u32_t], fdt);
    let fd_dir_ty = a.ty_fun(nat, fdt);
    let fd_case_f = ty_fun_many(a, &[nat, nat, u32_t], tv0);
    let fd_case_d = a.ty_fun(nat, tv0);
    let fd_case_ty = ty_fun_many(a, &[fd_case_f, fd_case_d, fdt], tv0);
    for (cid, ty) in [
        (C_ABS_FD_TARGET, abs_fdt),
        (C_REP_FD_TARGET, rep_fdt),
        (C_MK_FD_TARGET, abs_fdt),
        (C_FD_TARGET_SUM, rep_fdt),
        (C_FD_FILE, fd_file_ty),
        (C_FD_DIR, fd_dir_ty),
    ] {
        a.consts.entry(cid).or_insert(ConstSig { ty_arity: 0, ty });
    }
    a.consts.entry(C_FD_CASE).or_insert(ConstSig {
        ty_arity: 1,
        ty: fd_case_ty,
    });

    // PosixDisk
    a.type_arities.entry(TY_POSIX_DISK).or_insert(0);
    let disk = ty_posix_disk(a);
    let imap = ty_inode_map(a);
    let dw = ty_dirty_write(a);
    let dw_list = ty_list(a, dw);
    let dmap = ty_dir_map(a);
    let dd = ty_dirty_dir(a);
    let dd_list = ty_list(a, dd);
    let fdmap = ty_fd_map(a);
    let fe_list = ty_list(a, fe);
    let disk_rep = {
        let p6 = ty_pair(a, fdmap, fe_list);
        let p5 = ty_pair(a, dd_list, p6);
        let p4 = ty_pair(a, dmap, p5);
        let p3 = ty_pair(a, dmap, p4);
        let p2 = ty_pair(a, dw_list, p3);
        let p1 = ty_pair(a, imap, p2);
        ty_pair(a, imap, p1)
    };
    let abs_disk = a.ty_fun(disk_rep, disk);
    let rep_disk = a.ty_fun(disk, disk_rep);
    let mk_disk = ty_fun_many(
        a,
        &[imap, imap, dw_list, dmap, dmap, dd_list, fdmap, fe_list],
        disk,
    );
    let d_inodes = a.ty_fun(disk, imap);
    let d_dw = a.ty_fun(disk, dw_list);
    let d_dm = a.ty_fun(disk, dmap);
    let d_dd = a.ty_fun(disk, dd_list);
    let d_fds = a.ty_fun(disk, fdmap);
    let d_fl = a.ty_fun(disk, fe_list);
    for (cid, ty) in [
        (C_ABS_POSIX_DISK, abs_disk),
        (C_REP_POSIX_DISK, rep_disk),
        (C_MK_POSIX_DISK, mk_disk),
        (C_DISK_INODES, d_inodes),
        (C_DISK_DURABLE_INODES, d_inodes),
        (C_DISK_DIRTY_WRITES, d_dw),
        (C_DISK_DIR_ENTRIES, d_dm),
        (C_DISK_DURABLE_DIR, d_dm),
        (C_DISK_DIRTY_DIRS, d_dd),
        (C_DISK_OPEN_FDS, d_fds),
        (C_DISK_FAULT_LOG, d_fl),
    ] {
        a.consts.entry(cid).or_insert(ConstSig { ty_arity: 0, ty });
    }

    // CrashSchedule
    a.type_arities.entry(TY_CRASH_SCHED).or_insert(0);
    let sched = ty_crash_sched(a);
    let mask_ty = ty_fun_many(a, &[nat, nat, nat], b);
    let idx_ty = ty_fun_many(a, &[nat, nat], nat);
    let opt_s4k = ty_option(a, s4k);
    let lying_ty = ty_fun_many(a, &[nat, nat], opt_s4k);
    let sched_rep = {
        let p4 = ty_pair(a, dd_list, lying_ty);
        let p3 = ty_pair(a, idx_ty, p4);
        let p2 = ty_pair(a, idx_ty, p3);
        let p1 = ty_pair(a, mask_ty, p2);
        ty_pair(a, dw_list, p1)
    };
    let abs_sched = a.ty_fun(sched_rep, sched);
    let rep_sched = a.ty_fun(sched, sched_rep);
    let mk_sched = ty_fun_many(
        a,
        &[dw_list, mask_ty, idx_ty, idx_ty, dd_list, lying_ty],
        sched,
    );
    let s_w = a.ty_fun(sched, dw_list);
    let s_m = a.ty_fun(sched, mask_ty);
    let s_i = a.ty_fun(sched, idx_ty);
    let s_d = a.ty_fun(sched, dd_list);
    let s_l = a.ty_fun(sched, lying_ty);
    let honest_ty = a.ty_fun(sched, b);
    for (cid, ty) in [
        (C_ABS_CRASH_SCHED, abs_sched),
        (C_REP_CRASH_SCHED, rep_sched),
        (C_MK_CRASH_SCHED, mk_sched),
        (C_SCHED_WRITES, s_w),
        (C_SCHED_SUB_MASK, s_m),
        (C_SCHED_TEAR_IDX, s_i),
        (C_SCHED_BYTE_CUT, s_i),
        (C_SCHED_DIRS, s_d),
        (C_SCHED_LYING_CORRUPT, s_l),
        (C_HONEST_DRIVE, honest_ty),
    ] {
        a.consts.entry(cid).or_insert(ConstSig { ty_arity: 0, ty });
    }

    // DiskOpTag enum
    a.type_arities.entry(TY_DISK_OP_TAG).or_insert(0);
    let optag = ty_disk_op_tag(a);
    let is_ot = a.ty_fun(nat, b);
    let abs_ot = a.ty_fun(nat, optag);
    let rep_ot = a.ty_fun(optag, nat);
    for (cid, ty) in [
        (C_IS_DISK_OP_TAG, is_ot),
        (C_ABS_DISK_OP_TAG, abs_ot),
        (C_REP_DISK_OP_TAG, rep_ot),
        (C_OP_FS_WRITE, optag),
        (C_OP_SPONT_FLUSH, optag),
        (C_OP_FS_FSYNC_FILE, optag),
        (C_OP_FS_CLOSE, optag),
        (C_OP_FS_RENAME, optag),
        (C_OP_FS_FSYNC_DIR, optag),
        (C_OP_LOG_FAULT, optag),
        (C_OP_CRASH, optag),
    ] {
        a.consts.entry(cid).or_insert(ConstSig { ty_arity: 0, ty });
    }

    // Transitions
    let imap_set_ty = ty_fun_many(a, &[imap, dw], imap);
    let imap_tear_ty = ty_fun_many(a, &[sched, imap, dw], imap);
    let apply_wl_ty = ty_fun_many(a, &[imap, dw_list], imap);
    let apply_cw_ty = ty_fun_many(a, &[sched, imap, dw_list], imap);
    let apply_lc_ty = ty_fun_many(a, &[sched, imap], imap);
    let apply_dl_ty = ty_fun_many(a, &[dmap, dd_list], dmap);
    let d_wr_ty = ty_fun_many(a, &[disk, nat, nat, s4k], disk);
    let d_fsf_ty = ty_fun_many(a, &[disk, nat], disk);
    let d_cl_ty = ty_fun_many(a, &[disk, u32_t], disk);
    let d_ren_ty = ty_fun_many(a, &[disk, nat, bs, nat, bs], disk);
    let d_lf_ty = ty_fun_many(a, &[disk, fe], disk);
    let d_rel_ty = ty_fun_many(a, &[disk, disk], b);
    let crash_ty = ty_fun_many(a, &[disk, sched], disk);
    let handler_ty = ty_fun_many(a, &[optag, disk, disk], b);
    for (cid, ty) in [
        (C_INODE_MAP_SET, imap_set_ty),
        (C_INODE_MAP_TEAR, imap_tear_ty),
        (C_APPLY_WRITE_LIST, apply_wl_ty),
        (C_APPLY_CRASH_WRITES, apply_cw_ty),
        (C_APPLY_LYING_CORRUPT, apply_lc_ty),
        (C_APPLY_DIR_LIST, apply_dl_ty),
        (C_DISK_WRITE_SECTOR, d_wr_ty),
        (C_DISK_FSYNC_FILE, d_fsf_ty),
        (C_DISK_CLOSE_FD, d_cl_ty),
        (C_DISK_RENAME, d_ren_ty),
        (C_DISK_FSYNC_DIR, d_fsf_ty),
        (C_DISK_LOG_FAULT, d_lf_ty),
        (C_SPONTANEOUS_FLUSH_REL, d_rel_ty),
        (C_CRASH_STEP, crash_ty),
        (C_POSIX_DISK_HANDLER, handler_ty),
    ] {
        a.consts.entry(cid).or_insert(ConstSig { ty_arity: 0, ty });
    }

    // Framing, verify, recovery
    let le4_to_bs = a.ty_fun(b4, bs);
    let bs_to_le4 = a.ty_fun(bs, b4);
    let le8_to_bs = a.ty_fun(b8, bs);
    let bs_to_le8 = a.ty_fun(bs, b8);
    let blk_body_ty = ty_fun_many(a, &[u64_t, u64_t, d128, bs], bs);
    let blk_frame_ty = ty_fun_many(a, &[u64_t, u64_t, d128, bs, d128], bs);
    let enc_blk_ty = ty_fun_many(a, &[h_ty, u64_t, u64_t, d128, bs], bs);
    let parsed_t = ty_parsed_blk(a);
    let opt_parsed = ty_option(a, parsed_t);
    let parse_ty = a.ty_fun(bs, opt_parsed);
    let ver_t = ty_verified_blk(a);
    let opt_ver = ty_option(a, ver_t);
    let verify_ty = ty_fun_many(a, &[h_ty, d128, bs], opt_ver);
    let rec_res = ty_pair(a, opt_ver, disk);
    let rec_load_ty = ty_fun_many(a, &[h_ty, d128, disk, nat, bs], rec_res);
    let rec_val_ty = ty_fun_many(a, &[h_ty, d128, disk, nat, bs], opt_ver);
    let rec_disk_ty = ty_fun_many(a, &[h_ty, d128, disk, nat, bs], disk);
    let ls4k = ty_list(a, s4k);
    let lver = ty_list(a, ver_t);
    let wal_res = ty_pair(a, lver, disk);
    let wal_scan_ty = ty_fun_many(a, &[h_ty, ls4k, d128, u64_t, disk], wal_res);
    let wal_rec_ty = ty_fun_many(a, &[h_ty, d128, disk, nat], wal_res);

    let dur_ack_ty = ty_fun_many(a, &[h_ty, d128, disk, nat, bs, ver_t], b);
    let aw_inv_ty = ty_fun_many(a, &[h_ty, d128, disk, nat, bs, ver_t, ver_t], b);
    let aw_d1_ty = ty_fun_many(a, &[disk, nat, s4k], disk);
    let aw_d2_ty = ty_fun_many(a, &[disk, nat, s4k], disk);
    let aw_d3_ty = ty_fun_many(a, &[disk, nat, s4k, u32_t], disk);
    let aw_d4_ty = ty_fun_many(a, &[disk, nat, s4k, u32_t, nat, bs, bs], disk);
    let aw_d5_ty = ty_fun_many(a, &[disk, nat, s4k, u32_t, nat, bs, bs], disk);

    let _ = tv1;
    for (cid, ty) in [
        (C_TAG_DISK_BLK, bs),
        (C_MAGIC_WLOG, bs),
        (C_LE4_TO_BYTES, le4_to_bs),
        (C_BYTES_TO_LE4, bs_to_le4),
        (C_LE8_TO_BYTES, le8_to_bs),
        (C_BYTES_TO_LE8, bs_to_le8),
        (C_DISK_BLK_BODY, blk_body_ty),
        (C_DISK_BLK_PREIMAGE, blk_body_ty),
        (C_DISK_BLK_FRAME, blk_frame_ty),
        (C_ENCODE_DISK_BLK, enc_blk_ty),
        (C_PARSE_DISK_BLK, parse_ty),
        (C_VERIFY_DISK_BLK, verify_ty),
        (C_EV_MISSING, fe),
        (C_EV_EMPTY, fe),
        (C_EV_CORRUPT, fe),
        (C_EV_WAL_TORN, fe),
        (C_EV_WAL_SEQ, fe),
        (C_RECOVERY_LOAD, rec_load_ty),
        (C_RECOVERY_LOAD_VAL, rec_val_ty),
        (C_RECOVERY_LOAD_DISK, rec_disk_ty),
        (C_WAL_SCAN, wal_scan_ty),
        (C_WAL_RECOVER, wal_rec_ty),
        (C_DURABLE_ON_ACK, dur_ack_ty),
        (C_ATOMIC_WRITE_INV, aw_inv_ty),
        (C_ATOMIC_WRITE_D1, aw_d1_ty),
        (C_ATOMIC_WRITE_D2, aw_d2_ty),
        (C_ATOMIC_WRITE_D3, aw_d3_ty),
        (C_ATOMIC_WRITE_D4, aw_d4_ty),
        (C_ATOMIC_WRITE_D5, aw_d5_ty),
        (C_BUGGY_OMIT_DIR_FSYNC, aw_d4_ty),
        (C_BUGGY_OMIT_FILE_FSYNC, aw_d5_ty),
        (C_BUGGY_INPLACE_WRITE, aw_d1_ty),
    ] {
        a.consts.entry(cid).or_insert(ConstSig { ty_arity: 0, ty });
    }
}

// ============================================================================
// Reusable `CombProof` Helpers (Zero Panics)
// ============================================================================

fn cp_list_fold_nil(
    cp: &mut CombProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    acc_ty: TypeId,
    base: TermId,
    step: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let vb = cp.arena_mut().mk_fvar(0, tv1);
    let fty = {
        let bb = cp.arena_mut().ty_fun(tv1, tv1);
        cp.arena_mut().ty_fun(tv0, bb)
    };
    let vf = cp.arena_mut().mk_fvar(1, fty);
    let nil0 = mk_nil(cp.arena_mut(), tv0);
    let lhs = mk_list_fold(cp.arena_mut(), tv0, tv1, vb, vf, nil0);
    let schema = cp.arena_mut().mk_eq_typed(tv1, lhs, vb);
    let fty_c = {
        let bb = cp.arena_mut().ty_fun(acc_ty, acc_ty);
        cp.arena_mut().ty_fun(elem_ty, bb)
    };
    cp.use_lemma(
        nl.list_fold_nil,
        schema,
        vec![(0, elem_ty), (1, acc_ty)],
        vec![(0, acc_ty, base), (1, fty_c, step)],
    )
}

#[allow(clippy::too_many_arguments)]
fn cp_list_fold_cons(
    cp: &mut CombProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    acc_ty: TypeId,
    base: TermId,
    step: TermId,
    e: TermId,
    t: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let l0 = ty_list(cp.arena_mut(), tv0);
    let vb = cp.arena_mut().mk_fvar(0, tv1);
    let fty = {
        let bb = cp.arena_mut().ty_fun(tv1, tv1);
        cp.arena_mut().ty_fun(tv0, bb)
    };
    let vf = cp.arena_mut().mk_fvar(1, fty);
    let ve = cp.arena_mut().mk_fvar(2, tv0);
    let vt = cp.arena_mut().mk_fvar(3, l0);
    let c_et = mk_cons(cp.arena_mut(), tv0, ve, vt);
    let lhs = mk_list_fold(cp.arena_mut(), tv0, tv1, vb, vf, c_et);
    let rec = mk_list_fold(cp.arena_mut(), tv0, tv1, vb, vf, vt);
    let rhs = mk_app2(cp.arena_mut(), vf, ve, rec);
    let schema = cp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
    let fty_c = {
        let bb = cp.arena_mut().ty_fun(acc_ty, acc_ty);
        cp.arena_mut().ty_fun(elem_ty, bb)
    };
    let lc = ty_list(cp.arena_mut(), elem_ty);
    cp.use_lemma(
        nl.list_fold_cons,
        schema,
        vec![(0, elem_ty), (1, acc_ty)],
        vec![
            (0, acc_ty, base),
            (1, fty_c, step),
            (2, elem_ty, e),
            (3, lc, t),
        ],
    )
}

fn cp_append_nil(
    cp: &mut CombProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    ys: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let l0 = ty_list(cp.arena_mut(), tv0);
    let vys = cp.arena_mut().mk_fvar(0, l0);
    let nil0 = mk_nil(cp.arena_mut(), tv0);
    let lhs = mk_append(cp.arena_mut(), tv0, nil0, vys);
    let schema = cp.arena_mut().mk_eq_typed(l0, lhs, vys);
    let lc = ty_list(cp.arena_mut(), elem_ty);
    cp.use_lemma(nl.append_nil, schema, vec![(0, elem_ty)], vec![(0, lc, ys)])
}

fn cp_append_cons(
    cp: &mut CombProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    e: TermId,
    xs: TermId,
    ys: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let l0 = ty_list(cp.arena_mut(), tv0);
    let ve = cp.arena_mut().mk_fvar(0, tv0);
    let vxs = cp.arena_mut().mk_fvar(1, l0);
    let vys = cp.arena_mut().mk_fvar(2, l0);
    let c_ex = mk_cons(cp.arena_mut(), tv0, ve, vxs);
    let lhs = mk_append(cp.arena_mut(), tv0, c_ex, vys);
    let app_xy = mk_append(cp.arena_mut(), tv0, vxs, vys);
    let rhs = mk_cons(cp.arena_mut(), tv0, ve, app_xy);
    let schema = cp.arena_mut().mk_eq_typed(l0, lhs, rhs);
    let lc = ty_list(cp.arena_mut(), elem_ty);
    cp.use_lemma(
        nl.append_cons,
        schema,
        vec![(0, elem_ty)],
        vec![(0, elem_ty, e), (1, lc, xs), (2, lc, ys)],
    )
}

fn cp_list_cons_neq_nil(
    cp: &mut CombProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    e: TermId,
    t: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let l0 = ty_list(cp.arena_mut(), tv0);
    let ve = cp.arena_mut().mk_fvar(0, tv0);
    let vt = cp.arena_mut().mk_fvar(1, l0);
    let c = mk_cons(cp.arena_mut(), tv0, ve, vt);
    let n = mk_nil(cp.arena_mut(), tv0);
    let eq = cp.arena_mut().mk_eq_typed(l0, c, n);
    let schema = mk_c_not(cp.arena_mut(), eq);
    let lc = ty_list(cp.arena_mut(), elem_ty);
    cp.use_lemma(
        nl.list_cons_neq_nil,
        schema,
        vec![(0, elem_ty)],
        vec![(0, elem_ty, e), (1, lc, t)],
    )
}

fn cp_list_len_nil(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    elem_ty: TypeId,
) -> Result<Step, CombError> {
    let nat = ty_nat(cp.arena_mut());
    let tv0 = cp.arena_mut().ty_var(0);
    let nil0 = mk_nil(cp.arena_mut(), tv0);
    let lhs = mk_list_len(cp.arena_mut(), tv0, nil0);
    let nz = mk_nat_zero(cp.arena_mut());
    let schema = cp.arena_mut().mk_eq_typed(nat, lhs, nz);
    cp.use_lemma(na.list_len_nil, schema, vec![(0, elem_ty)], vec![])
}

fn cp_list_len_cons(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    elem_ty: TypeId,
    e: TermId,
    t: TermId,
) -> Result<Step, CombError> {
    let nat = ty_nat(cp.arena_mut());
    let tv0 = cp.arena_mut().ty_var(0);
    let l0 = ty_list(cp.arena_mut(), tv0);
    let ve = cp.arena_mut().mk_fvar(0, tv0);
    let vt = cp.arena_mut().mk_fvar(1, l0);
    let c = mk_cons(cp.arena_mut(), tv0, ve, vt);
    let lhs = mk_list_len(cp.arena_mut(), tv0, c);
    let lt = mk_list_len(cp.arena_mut(), tv0, vt);
    let rhs = mk_nat_suc(cp.arena_mut(), lt);
    let schema = cp.arena_mut().mk_eq_typed(nat, lhs, rhs);
    let lc = ty_list(cp.arena_mut(), elem_ty);
    cp.use_lemma(
        na.list_len_cons,
        schema,
        vec![(0, elem_ty)],
        vec![(0, elem_ty, e), (1, lc, t)],
    )
}

fn cp_list_nth_nil(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    elem_ty: TypeId,
    idx: TermId,
) -> Result<Step, CombError> {
    let nat = ty_nat(cp.arena_mut());
    let tv0 = cp.arena_mut().ty_var(0);
    let o0 = ty_option(cp.arena_mut(), tv0);
    let vi = cp.arena_mut().mk_fvar(0, nat);
    let nil0 = mk_nil(cp.arena_mut(), tv0);
    let lhs = mk_list_nth(cp.arena_mut(), tv0, nil0, vi);
    let rhs = mk_none(cp.arena_mut(), tv0);
    let schema = cp.arena_mut().mk_eq_typed(o0, lhs, rhs);
    cp.use_lemma(
        na.list_nth_nil,
        schema,
        vec![(0, elem_ty)],
        vec![(0, nat, idx)],
    )
}

fn cp_list_nth_cons_zero(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    elem_ty: TypeId,
    e: TermId,
    t: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let o0 = ty_option(cp.arena_mut(), tv0);
    let l0 = ty_list(cp.arena_mut(), tv0);
    let ve = cp.arena_mut().mk_fvar(0, tv0);
    let vt = cp.arena_mut().mk_fvar(1, l0);
    let c = mk_cons(cp.arena_mut(), tv0, ve, vt);
    let nz = mk_nat_zero(cp.arena_mut());
    let lhs = mk_list_nth(cp.arena_mut(), tv0, c, nz);
    let rhs = mk_some(cp.arena_mut(), tv0, ve);
    let schema = cp.arena_mut().mk_eq_typed(o0, lhs, rhs);
    let lc = ty_list(cp.arena_mut(), elem_ty);
    cp.use_lemma(
        na.list_nth_cons_zero,
        schema,
        vec![(0, elem_ty)],
        vec![(0, elem_ty, e), (1, lc, t)],
    )
}

fn cp_opt_case_none(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    elem_ty: TypeId,
    res_ty: TypeId,
    on_none: TermId,
    on_some: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let f01 = cp.arena_mut().ty_fun(tv0, tv1);
    let zn = cp.arena_mut().mk_fvar(0, tv1);
    let zs = cp.arena_mut().mk_fvar(1, f01);
    let nn = mk_none(cp.arena_mut(), tv0);
    let lhs = mk_opt_case(cp.arena_mut(), tv0, tv1, nn, zn, zs);
    let schema = cp.arena_mut().mk_eq_typed(tv1, lhs, zn);
    let f_c = cp.arena_mut().ty_fun(elem_ty, res_ty);
    cp.use_lemma(
        na.opt_case_none,
        schema,
        vec![(0, elem_ty), (1, res_ty)],
        vec![(0, res_ty, on_none), (1, f_c, on_some)],
    )
}

fn cp_opt_case_some(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    elem_ty: TypeId,
    res_ty: TypeId,
    x: TermId,
    on_none: TermId,
    on_some: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let tv1 = cp.arena_mut().ty_var(1);
    let f01 = cp.arena_mut().ty_fun(tv0, tv1);
    let zx = cp.arena_mut().mk_fvar(0, tv0);
    let zn = cp.arena_mut().mk_fvar(1, tv1);
    let zs = cp.arena_mut().mk_fvar(2, f01);
    let sx = mk_some(cp.arena_mut(), tv0, zx);
    let lhs = mk_opt_case(cp.arena_mut(), tv0, tv1, sx, zn, zs);
    let rhs = cp.arena_mut().mk_app(zs, zx);
    let schema = cp.arena_mut().mk_eq_typed(tv1, lhs, rhs);
    let f_c = cp.arena_mut().ty_fun(elem_ty, res_ty);
    cp.use_lemma(
        na.opt_case_some,
        schema,
        vec![(0, elem_ty), (1, res_ty)],
        vec![(0, elem_ty, x), (1, res_ty, on_none), (2, f_c, on_some)],
    )
}

fn cp_opt_cases(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    elem_ty: TypeId,
    opt: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let o0 = ty_option(cp.arena_mut(), tv0);
    let vo = cp.arena_mut().mk_fvar(0, o0);
    let vx = cp.arena_mut().mk_fvar(1, tv0);
    let nn = mk_none(cp.arena_mut(), tv0);
    let sx = mk_some(cp.arena_mut(), tv0, vx);
    let e1 = cp.arena_mut().mk_eq_typed(o0, vo, nn);
    let e2 = cp.arena_mut().mk_eq_typed(o0, vo, sx);
    let ex = mk_c_exists(cp.arena_mut(), 1, tv0, e2);
    let schema = mk_c_or(cp.arena_mut(), e1, ex);
    let oc = ty_option(cp.arena_mut(), elem_ty);
    cp.use_lemma(na.opt_cases, schema, vec![(0, elem_ty)], vec![(0, oc, opt)])
}

fn cp_opt_some_inj(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    elem_ty: TypeId,
    x: TermId,
    y: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let o0 = ty_option(cp.arena_mut(), tv0);
    let vx = cp.arena_mut().mk_fvar(0, tv0);
    let vy = cp.arena_mut().mk_fvar(1, tv0);
    let sx = mk_some(cp.arena_mut(), tv0, vx);
    let sy = mk_some(cp.arena_mut(), tv0, vy);
    let hyp = cp.arena_mut().mk_eq_typed(o0, sx, sy);
    let eq = cp.arena_mut().mk_eq_typed(tv0, vx, vy);
    let schema = mk_c_imp(cp.arena_mut(), hyp, eq);
    cp.use_lemma(
        pc.opt_some_inj,
        schema,
        vec![(0, elem_ty)],
        vec![(0, elem_ty, x), (1, elem_ty, y)],
    )
}

fn cp_opt_some_neq_none(
    cp: &mut CombProof<'_>,
    pc: &ProofCombinatorHashes,
    elem_ty: TypeId,
    x: TermId,
) -> Result<Step, CombError> {
    let tv0 = cp.arena_mut().ty_var(0);
    let o0 = ty_option(cp.arena_mut(), tv0);
    let vx = cp.arena_mut().mk_fvar(0, tv0);
    let sx = mk_some(cp.arena_mut(), tv0, vx);
    let nn = mk_none(cp.arena_mut(), tv0);
    let eq = cp.arena_mut().mk_eq_typed(o0, sx, nn);
    let schema = mk_c_not(cp.arena_mut(), eq);
    cp.use_lemma(
        pc.opt_some_neq_none,
        schema,
        vec![(0, elem_ty)],
        vec![(0, elem_ty, x)],
    )
}

fn cp_rec_proj_mk(
    cp: &mut CombProof<'_>,
    rec: &RecordDefTypeHashes,
    proj_idx: usize,
    mk_id: u32,
    proj_id: u32,
    field_tys: &[TypeId],
    vals: &[TermId],
) -> Result<Step, CombError> {
    let vars: Vec<TermId> = field_tys
        .iter()
        .enumerate()
        .map(|(i, &ty)| cp.arena_mut().mk_fvar(i as u32, ty))
        .collect();
    let mk_c = cp.arena_mut().mk_const0(mk_id);
    let proj_c = cp.arena_mut().mk_const0(proj_id);
    let mk_vars = mk_app_many(cp.arena_mut(), mk_c, &vars);
    let lhs = cp.arena_mut().mk_app(proj_c, mk_vars);
    let schema = cp.arena_mut().mk_eq_typed(field_tys[proj_idx], lhs, vars[proj_idx]);
    let subst: Vec<(u32, TypeId, TermId)> = field_tys
        .iter()
        .zip(vals.iter())
        .enumerate()
        .map(|(i, (&ty, &v))| (i as u32, ty, v))
        .collect();
    let h = rec
        .proj_mk
        .get(proj_idx)
        .copied()
        .ok_or(CombError::Rule("record proj_idx out of bounds"))?;
    cp.use_lemma(h, schema, vec![], subst)
}

/// Derive `⊢ (a = b) = FALSE` from `⊢ ¬(a = b)`.
fn cp_neq_to_eq_false(
    cp: &mut CombProof<'_>,
    l: &LogicHashes,
    th_neq: Step,
) -> Result<Step, CombError> {
    cp.not_to_eq_false(l, th_neq)
}

/// Derive `⊢ COND c t e = t` from `⊢ c`.
fn cp_cond_of_true(
    cp: &mut CombProof<'_>,
    l: &LogicHashes,
    res_ty: TypeId,
    th_c: Step,
    t: TermId,
    e: TermId,
) -> Result<Step, CombError> {
    let eq_t = cp.eq_to_true(l, th_c);
    let cond_c = cp.arena_mut().mk_const(C_COND, vec![res_ty]);
    let rt = cp.refl(t)?;
    let re = cp.refl(e)?;
    let s1 = cp.app_many_eq(cond_c, &[eq_t, rt, re])?;
    let s2 = cp.cond_true(l, res_ty, t, e)?;
    cp.trans(s1, s2)
}

/// Derive `⊢ COND c t e = e` from `⊢ ¬c`.
fn cp_cond_of_false(
    cp: &mut CombProof<'_>,
    l: &LogicHashes,
    res_ty: TypeId,
    th_not_c: Step,
    t: TermId,
    e: TermId,
) -> Result<Step, CombError> {
    let eq_f = cp.not_to_eq_false(l, th_not_c)?;
    let cond_c = cp.arena_mut().mk_const(C_COND, vec![res_ty]);
    let rt = cp.refl(t)?;
    let re = cp.refl(e)?;
    let s1 = cp.app_many_eq(cond_c, &[eq_f, rt, re])?;
    let s2 = cp.cond_false(l, res_ty, t, e)?;
    cp.trans(s1, s2)
}

/// Derive `⊢ (p ∨ FALSE) = p` and `⊢ (FALSE ∨ p) = p` or boolean case split on `c`.
fn cp_bool_eq_iff(
    cp: &mut CombProof<'_>,
    l: &LogicHashes,
    a_tm: TermId,
    b_tm: TermId,
    fwd: Step,
    bwd: Step,
) -> Result<Step, CombError> {
    let ha = cp.assume(a_tm);
    let hb = cp.mp(l, fwd, ha)?;
    let hb2 = cp.assume(b_tm);
    let ha2 = cp.mp(l, bwd, hb2)?;
    Ok(cp.deduct(hb, ha2))
}

/// Prove `⊢ (a = b) = TRUE` from `⊢ a = b`, then `COND (a = b) t e = t`.
fn cp_cond_refl(
    cp: &mut CombProof<'_>,
    l: &LogicHashes,
    res_ty: TypeId,
    x: TermId,
    t: TermId,
    e: TermId,
) -> Result<Step, CombError> {
    let rx = cp.refl(x)?;
    cp_cond_of_true(cp, l, res_ty, rx, t, e)
}

/// Derive `⊢ ¬(b = a)` from `⊢ ¬(a = b)`.
fn cp_neq_sym(
    cp: &mut CombProof<'_>,
    l: &LogicHashes,
    ty: TypeId,
    a_tm: TermId,
    b_tm: TermId,
    th_neq_ab: Step,
) -> Result<Step, CombError> {
    let eq_ba = cp.arena_mut().mk_eq_typed(ty, b_tm, a_tm);
    let h = cp.assume(eq_ba);
    let eq_ab = cp.sym(h)?;
    let fls = cp.not_elim(l, th_neq_ab, eq_ab)?;
    cp.not_intro(l, eq_ba, fls)
}

/// Derive `⊢ LIST_LEN [e_0, ..., e_{k-1}] = numeral(k)` for a concrete slice of terms.
fn cp_prove_list_len_lit(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    elem_ty: TypeId,
    elems: &[TermId],
) -> Result<Step, CombError> {
    let mut cur_list = mk_nil(cp.arena_mut(), elem_ty);
    let mut cur_eq = cp_list_len_nil(cp, na, elem_ty)?; // len [] = 0
    for (i, &e) in elems.iter().rev().enumerate() {
        let step_cons = cp_list_len_cons(cp, na, elem_ty, e, cur_list)?;
        let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
        let s_cong = cp.app_eq(suc_c, cur_eq)?;
        cur_eq = cp.trans(step_cons, s_cong)?;
        cur_list = mk_cons(cp.arena_mut(), elem_ty, e, cur_list);
        let _ = i;
    }
    // Convert unary Suc^k 0 to binary numeral(k)
    let num_eq_unary = cp.prove_numeral_eq_unary(na, elems.len() as u32)?;
    let unary_eq_num = cp.sym(num_eq_unary)?;
    cp.trans(cur_eq, unary_eq_num)
}

// ============================================================================
// Internal Admission Sub-Structures
// ============================================================================

struct ListCombHashes {
    list_mem_def: Hash,
    list_mem_unfold: Hash,
    list_mem_nil: Hash,
    list_mem_cons: Hash,
    list_mem_here: Hash,
    list_mem_there: Hash,
    list_mem_append: Hash,
    list_filter_def: Hash,
    list_filter_unfold: Hash,
    list_filter_nil: Hash,
    list_filter_cons: Hash,
    list_filter_mem: Hash,
    list_head_opt_def: Hash,
    list_head_opt_unfold: Hash,
    list_head_opt_nil: Hash,
    list_head_opt_cons: Hash,
    list_head_or_def: Hash,
    list_head_or_unfold: Hash,
    list_head_or_nil: Hash,
    list_head_or_cons: Hash,
    list_tail_def: Hash,
    list_tail_unfold: Hash,
    list_tail_nil: Hash,
    list_tail_cons: Hash,
    list_replicate_def: Hash,
    list_replicate_unfold: Hash,
    list_replicate_zero: Hash,
    list_replicate_suc: Hash,
    list_len_replicate: Hash,
    list_take_def: Hash,
    list_take_unfold: Hash,
    list_take_zero: Hash,
    list_take_suc_cons: Hash,
    list_take_append_len: Hash,
    list_drop_def: Hash,
    list_drop_unfold: Hash,
    list_drop_zero: Hash,
    list_drop_suc_cons: Hash,
    list_drop_append_len: Hash,
    list_append_assoc: Hash,
    list_append_nil_r: Hash,
    list_len_append: Hash,
    list_nth_or_def: Hash,
    list_nth_or_unfold: Hash,
    list_nth_or_zero_cons: Hash,
    list_nth_or_suc_cons: Hash,
    list_set_at_def: Hash,
    list_set_at_unfold: Hash,
    list_set_at_zero: Hash,
    list_set_at_suc: Hash,
    list_nth_set_at_zero: Hash,
    tabulate_from_def: Hash,
    tabulate_from_unfold: Hash,
    tabulate_from_zero: Hash,
    tabulate_from_suc: Hash,
    tabulate_from_len: Hash,
    tabulate_from_ext: Hash,
    tabulate_from_split: Hash,
    tabulate_list_nth_or: Hash,
    subset_reorder_def: Hash,
    subset_reorder_unfold: Hash,
}

fn admit_list_combinators(core: &mut Core, bv: &BvTheoryHashes) -> Result<ListCombHashes, CombError> {
    let pc = &bv.pc;
    let na = &pc.na;
    let nl = &na.nl;
    let l = &nl.logic;

    // 1. LIST_MEM x xs := LIST_FOLD FALSE (λh acc. (x = h) ∨ acc) xs
    let list_mem_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b = a.ty_bool();
        let tv0 = a.ty_var(0);
        let l0 = ty_list(a, tv0);
        let vx = a.mk_fvar(0, tv0);
        let vxs = a.mk_fvar(1, l0);
        let vh = a.mk_fvar(2, tv0);
        let vacc = a.mk_fvar(3, b);
        let eq = a.mk_eq_typed(tv0, vx, vh);
        let step_b = mk_c_or(a, eq, vacc);
        let step = mk_lam_many(a, &[(2, tv0), (3, b)], step_b);
        let cf = mk_c_false(a);
        let body = mk_list_fold(a, tv0, b, cf, step, vxs);
        Ok(mk_lam_many(a, &[(0, tv0), (1, l0)], body))
    };
    let list_mem_def = admit_def_const_safe(core, C_LIST_MEM, 1, register_posix_disk_sigs, list_mem_rhs)?;
    let list_mem_unfold = admit_unfold_safe(
        core,
        C_LIST_MEM,
        1,
        list_mem_def,
        |a| {
            let tv0 = a.ty_var(0);
            vec![tv0, ty_list(a, tv0)]
        },
        register_posix_disk_sigs,
        list_mem_rhs,
    )?;

    let list_mem_nil = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let vx = cp.arena_mut().mk_fvar(0, tv0);
        let vxs = cp.arena_mut().mk_fvar(1, l0);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let vh = cp.arena_mut().mk_fvar(2, tv0);
        let vacc = cp.arena_mut().mk_fvar(3, b);
        let eq = cp.arena_mut().mk_eq_typed(tv0, vx, vh);
        let step_b = mk_c_or(cp.arena_mut(), eq, vacc);
        let step = mk_lam_many(cp.arena_mut(), &[(2, tv0), (3, b)], step_b);
        let cf = mk_c_false(cp.arena_mut());
        let unf_s = {
            let lhs = mk_list_mem(cp.arena_mut(), tv0, vx, vxs);
            let rhs = mk_list_fold(cp.arena_mut(), tv0, b, cf, step, vxs);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let u = cp.use_lemma(list_mem_unfold, unf_s, vec![], vec![(1, l0, nil0)])?;
        let fnil = cp_list_fold_nil(cp, nl, tv0, b, cf, step)?;
        cp.trans(u, fnil)
    })?;

    let list_mem_cons = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let vx = cp.arena_mut().mk_fvar(0, tv0);
        let vxs = cp.arena_mut().mk_fvar(1, l0);
        let ve = cp.arena_mut().mk_fvar(2, tv0);
        let vt = cp.arena_mut().mk_fvar(3, l0);
        let vh = cp.arena_mut().mk_fvar(4, tv0);
        let vacc = cp.arena_mut().mk_fvar(5, b);
        let eq_xh = cp.arena_mut().mk_eq_typed(tv0, vx, vh);
        let step_b = mk_c_or(cp.arena_mut(), eq_xh, vacc);
        let step = mk_lam_many(cp.arena_mut(), &[(4, tv0), (5, b)], step_b);
        let cf = mk_c_false(cp.arena_mut());
        let unf_s = {
            let lhs = mk_list_mem(cp.arena_mut(), tv0, vx, vxs);
            let rhs = mk_list_fold(cp.arena_mut(), tv0, b, cf, step, vxs);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let cet = mk_cons(cp.arena_mut(), tv0, ve, vt);
        let u1 = cp.use_lemma(list_mem_unfold, unf_s, vec![], vec![(1, l0, cet)])?;
        let fc = cp_list_fold_cons(cp, nl, tv0, b, cf, step, ve, vt)?;
        let fold_t = mk_list_fold(cp.arena_mut(), tv0, b, cf, step, vt);
        let b1 = cp.beta_reduce_n(step, &[ve, fold_t])?;
        let u_t = cp.use_lemma(list_mem_unfold, unf_s, vec![], vec![(1, l0, vt)])?;
        let u_t_sym = cp.sym(u_t)?;
        let eq_xe = cp.arena_mut().mk_eq_typed(tv0, vx, ve);
        let or_c = cp.arena_mut().mk_const0(crate::logic::C_OR);
        let r_eq = cp.refl(eq_xe)?;
        let or_cong = cp.app2_eq(or_c, r_eq, u_t_sym)?;
        cp.trans_chain(&[u1, fc, b1, or_cong])
    })?;

    let list_mem_here = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let vx = cp.arena_mut().mk_fvar(0, tv0);
        let ve = cp.arena_mut().mk_fvar(2, tv0);
        let vt = cp.arena_mut().mk_fvar(3, l0);
        let cons_s = {
            let cet = mk_cons(cp.arena_mut(), tv0, ve, vt);
            let lhs = mk_list_mem(cp.arena_mut(), tv0, vx, cet);
            let eq = cp.arena_mut().mk_eq_typed(tv0, vx, ve);
            let mt = mk_list_mem(cp.arena_mut(), tv0, vx, vt);
            let rhs = mk_c_or(cp.arena_mut(), eq, mt);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let mc = cp.use_lemma(list_mem_cons, cons_s, vec![], vec![(2, tv0, vx)])?;
        let rx = cp.refl(vx)?;
        let mt = mk_list_mem(cp.arena_mut(), tv0, vx, vt);
        let or_r = cp.or_intro_l(l, rx, mt)?;
        cp.eq_mp_rev(mc, or_r)
    })?;

    let list_mem_there = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let vx = cp.arena_mut().mk_fvar(0, tv0);
        let ve = cp.arena_mut().mk_fvar(2, tv0);
        let vt = cp.arena_mut().mk_fvar(3, l0);
        let cons_s = {
            let cet = mk_cons(cp.arena_mut(), tv0, ve, vt);
            let lhs = mk_list_mem(cp.arena_mut(), tv0, vx, cet);
            let eq = cp.arena_mut().mk_eq_typed(tv0, vx, ve);
            let mt = mk_list_mem(cp.arena_mut(), tv0, vx, vt);
            let rhs = mk_c_or(cp.arena_mut(), eq, mt);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let mc = cp.ref_thm(list_mem_cons, cons_s);
        let mt = mk_list_mem(cp.arena_mut(), tv0, vx, vt);
        let h_mt = cp.assume(mt);
        let eq = cp.arena_mut().mk_eq_typed(tv0, vx, ve);
        let or_r = cp.or_intro_r(l, eq, h_mt)?;
        let res = cp.eq_mp_rev(mc, or_r)?;
        cp.disch(l, mt, res)
    })?;

    // LIST_MEM x (APPEND xs ys) = (LIST_MEM x xs ∨ LIST_MEM x ys)
    let list_mem_append = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let vx = cp.arena_mut().mk_fvar(0, tv0);
        let vxs = cp.arena_mut().mk_fvar(1, l0);
        let vys = cp.arena_mut().mk_fvar(2, l0);
        let vh = cp.arena_mut().mk_fvar(3, tv0);
        let vt = cp.arena_mut().mk_fvar(4, l0);

        let pred_body = {
            let app = mk_append(cp.arena_mut(), tv0, vxs, vys);
            let lhs = mk_list_mem(cp.arena_mut(), tv0, vx, app);
            let mx = mk_list_mem(cp.arena_mut(), tv0, vx, vxs);
            let my = mk_list_mem(cp.arena_mut(), tv0, vx, vys);
            let rhs = mk_c_or(cp.arena_mut(), mx, my);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let pred = mk_lam(cp.arena_mut(), 1, l0, pred_body);

        let mem_nil_s = {
            let n0 = mk_nil(cp.arena_mut(), tv0);
            let lhs = mk_list_mem(cp.arena_mut(), tv0, vx, n0);
            let cf = mk_c_false(cp.arena_mut());
            cp.arena_mut().mk_eq_typed(b, lhs, cf)
        };
        let mem_cons_s = {
            let ze = cp.arena_mut().mk_fvar(2, tv0);
            let zt = cp.arena_mut().mk_fvar(3, l0);
            let cet = mk_cons(cp.arena_mut(), tv0, ze, zt);
            let lhs = mk_list_mem(cp.arena_mut(), tv0, vx, cet);
            let eq = cp.arena_mut().mk_eq_typed(tv0, vx, ze);
            let mt = mk_list_mem(cp.arena_mut(), tv0, vx, zt);
            let rhs = mk_c_or(cp.arena_mut(), eq, mt);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };

        // Base: LIST_MEM x (APPEND [] ys) = (LIST_MEM x [] ∨ LIST_MEM x ys)
        let base = {
            let app_n = cp_append_nil(cp, nl, tv0, vys)?;
            let mem_x = cp.arena_mut().mk_const(C_LIST_MEM, vec![tv0]);
            let mem_x = cp.arena_mut().mk_app(mem_x, vx);
            let lhs_eq = cp.app_eq(mem_x, app_n)?; // mem x ([] ++ ys) = mem x ys
            let my = mk_list_mem(cp.arena_mut(), tv0, vx, vys);
            let cf = mk_c_false(cp.arena_mut());
            let mn = cp.ref_thm(list_mem_nil, mem_nil_s);
            let or_c = cp.arena_mut().mk_const0(crate::logic::C_OR);
            let r_my = cp.refl(my)?;
            let rhs_eq1 = cp.app2_eq(or_c, mn, r_my)?;
            // (FALSE ∨ my) = my
            let or_f_my = mk_c_or(cp.arena_mut(), cf, my);
            let fwd = {
                let h = cp.assume(or_f_my);
                let h_f = cp.assume(cf);
                let fe = cp.false_elim(l, h_f, my)?;
                let imp_f = cp.disch(l, cf, fe)?;
                let h_m = cp.assume(my);
                let imp_m = cp.disch(l, my, h_m)?;
                let r = cp.or_elim(l, h, imp_f, imp_m)?;
                cp.disch(l, or_f_my, r)?
            };
            let bwd = {
                let h = cp.assume(my);
                let r = cp.or_intro_r(l, cf, h)?;
                cp.disch(l, my, r)?
            };
            let rhs_eq2 = cp_bool_eq_iff(cp, l, or_f_my, my, fwd, bwd)?;
            let rhs_eq = cp.trans(rhs_eq1, rhs_eq2)?;
            let rhs_eq_s = cp.sym(rhs_eq)?;
            cp.trans(lhs_eq, rhs_eq_s)?
        };

        // Step: assume P(vt), prove P(vh :: vt)
        let step = {
            let app_t = mk_append(cp.arena_mut(), tv0, vt, vys);
            let mt_app = mk_list_mem(cp.arena_mut(), tv0, vx, app_t);
            let mt = mk_list_mem(cp.arena_mut(), tv0, vx, vt);
            let my = mk_list_mem(cp.arena_mut(), tv0, vx, vys);
            let or_mt_my = mk_c_or(cp.arena_mut(), mt, my);
            let ih_tm = cp.arena_mut().mk_eq_typed(b, mt_app, or_mt_my);
            let ih = cp.assume(ih_tm);

            let app_c = cp_append_cons(cp, nl, tv0, vh, vt, vys)?;
            let mem_x = cp.arena_mut().mk_const(C_LIST_MEM, vec![tv0]);
            let mem_x = cp.arena_mut().mk_app(mem_x, vx);
            let s1 = cp.app_eq(mem_x, app_c)?;
            let s2 = cp.use_lemma(
                list_mem_cons,
                mem_cons_s,
                vec![],
                vec![(2, tv0, vh), (3, l0, app_t)],
            )?;
            let eq_xh = cp.arena_mut().mk_eq_typed(tv0, vx, vh);
            let or_c = cp.arena_mut().mk_const0(crate::logic::C_OR);
            let r_eq = cp.refl(eq_xh)?;
            let s3 = cp.app2_eq(or_c, r_eq, ih)?;
            let lhs_eq = cp.trans_chain(&[s1, s2, s3])?; // = eq_xh ∨ (mt ∨ my)

            let s_mc = cp.use_lemma(
                list_mem_cons,
                mem_cons_s,
                vec![],
                vec![(2, tv0, vh), (3, l0, vt)],
            )?;
            let r_my = cp.refl(my)?;
            let rhs_eq = cp.app2_eq(or_c, s_mc, r_my)?; // = (eq_xh ∨ mt) ∨ my

            // Associativity of ∨: (eq_xh ∨ (mt ∨ my)) = ((eq_xh ∨ mt) ∨ my)
            let or_r = mk_c_or(cp.arena_mut(), eq_xh, or_mt_my);
            let or_em = mk_c_or(cp.arena_mut(), eq_xh, mt);
            let or_l = mk_c_or(cp.arena_mut(), or_em, my);
            let fwd = {
                let h = cp.assume(or_r);
                let c1 = {
                    let he = cp.assume(eq_xh);
                    let r1 = cp.or_intro_l(l, he, mt)?;
                    let r2 = cp.or_intro_l(l, r1, my)?;
                    cp.disch(l, eq_xh, r2)?
                };
                let c2 = {
                    let hmm = cp.assume(or_mt_my);
                    let d1 = {
                        let hm = cp.assume(mt);
                        let r1 = cp.or_intro_r(l, eq_xh, hm)?;
                        let r2 = cp.or_intro_l(l, r1, my)?;
                        cp.disch(l, mt, r2)?
                    };
                    let d2 = {
                        let hy = cp.assume(my);
                        let r2 = cp.or_intro_r(l, or_em, hy)?;
                        cp.disch(l, my, r2)?
                    };
                    let r = cp.or_elim(l, hmm, d1, d2)?;
                    cp.disch(l, or_mt_my, r)?
                };
                let r = cp.or_elim(l, h, c1, c2)?;
                cp.disch(l, or_r, r)?
            };
            let bwd = {
                let h = cp.assume(or_l);
                let c1 = {
                    let hem = cp.assume(or_em);
                    let d1 = {
                        let he = cp.assume(eq_xh);
                        let r = cp.or_intro_l(l, he, or_mt_my)?;
                        cp.disch(l, eq_xh, r)?
                    };
                    let d2 = {
                        let hm = cp.assume(mt);
                        let r1 = cp.or_intro_l(l, hm, my)?;
                        let r2 = cp.or_intro_r(l, eq_xh, r1)?;
                        cp.disch(l, mt, r2)?
                    };
                    let r = cp.or_elim(l, hem, d1, d2)?;
                    cp.disch(l, or_em, r)?
                };
                let c2 = {
                    let hy = cp.assume(my);
                    let r1 = cp.or_intro_r(l, mt, hy)?;
                    let r2 = cp.or_intro_r(l, eq_xh, r1)?;
                    cp.disch(l, my, r2)?
                };
                let r = cp.or_elim(l, h, c1, c2)?;
                cp.disch(l, or_l, r)?
            };
            let assoc = cp_bool_eq_iff(cp, l, or_r, or_l, fwd, bwd)?;
            let rhs_eq_s = cp.sym(rhs_eq)?;
            let body = cp.trans_chain(&[lhs_eq, assoc, rhs_eq_s])?;
            let imp = cp.disch(l, ih_tm, body)?;
            cp.forall_intro_many(l, &[(3, tv0), (4, l0)], imp)?
        };

        let all = cp.list_ind(nl, tv0, pred, base, step)?;
        cp.forall_elim(l, all, vxs)
    })?;

    // 2. LIST_FILTER p xs := LIST_FOLD [] (λh acc. COND (p h) (CONS h acc) acc) xs
    let list_filter_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b = a.ty_bool();
        let tv0 = a.ty_var(0);
        let l0 = ty_list(a, tv0);
        let pty = a.ty_fun(tv0, b);
        let vp = a.mk_fvar(0, pty);
        let vxs = a.mk_fvar(1, l0);
        let vh = a.mk_fvar(2, tv0);
        let vacc = a.mk_fvar(3, l0);
        let ph = a.mk_app(vp, vh);
        let ch = mk_cons(a, tv0, vh, vacc);
        let sb = mk_c_cond(a, l0, ph, ch, vacc);
        let step = mk_lam_many(a, &[(2, tv0), (3, l0)], sb);
        let nil0 = mk_nil(a, tv0);
        let body = mk_list_fold(a, tv0, l0, nil0, step, vxs);
        Ok(mk_lam_many(a, &[(0, pty), (1, l0)], body))
    };
    let list_filter_def =
        admit_def_const_safe(core, C_LIST_FILTER, 1, register_posix_disk_sigs, list_filter_rhs)?;
    let list_filter_unfold = admit_unfold_safe(
        core,
        C_LIST_FILTER,
        1,
        list_filter_def,
        |a| {
            let b = a.ty_bool();
            let tv0 = a.ty_var(0);
            vec![a.ty_fun(tv0, b), ty_list(a, tv0)]
        },
        register_posix_disk_sigs,
        list_filter_rhs,
    )?;

    let list_filter_nil = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let pty = cp.arena_mut().ty_fun(tv0, b);
        let vp = cp.arena_mut().mk_fvar(0, pty);
        let vxs = cp.arena_mut().mk_fvar(1, l0);
        let vh = cp.arena_mut().mk_fvar(2, tv0);
        let vacc = cp.arena_mut().mk_fvar(3, l0);
        let ph = cp.arena_mut().mk_app(vp, vh);
        let ch = mk_cons(cp.arena_mut(), tv0, vh, vacc);
        let sb = mk_c_cond(cp.arena_mut(), l0, ph, ch, vacc);
        let step = mk_lam_many(cp.arena_mut(), &[(2, tv0), (3, l0)], sb);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let unf_s = {
            let lhs = mk_list_filter(cp.arena_mut(), tv0, vp, vxs);
            let rhs = mk_list_fold(cp.arena_mut(), tv0, l0, nil0, step, vxs);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let u = cp.use_lemma(list_filter_unfold, unf_s, vec![], vec![(1, l0, nil0)])?;
        let fnil = cp_list_fold_nil(cp, nl, tv0, l0, nil0, step)?;
        cp.trans(u, fnil)
    })?;

    let list_filter_cons = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let pty = cp.arena_mut().ty_fun(tv0, b);
        let vp = cp.arena_mut().mk_fvar(0, pty);
        let vxs = cp.arena_mut().mk_fvar(1, l0);
        let ve = cp.arena_mut().mk_fvar(2, tv0);
        let vt = cp.arena_mut().mk_fvar(3, l0);
        let vh = cp.arena_mut().mk_fvar(4, tv0);
        let vacc = cp.arena_mut().mk_fvar(5, l0);
        let ph = cp.arena_mut().mk_app(vp, vh);
        let ch = mk_cons(cp.arena_mut(), tv0, vh, vacc);
        let sb = mk_c_cond(cp.arena_mut(), l0, ph, ch, vacc);
        let step = mk_lam_many(cp.arena_mut(), &[(4, tv0), (5, l0)], sb);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let unf_s = {
            let lhs = mk_list_filter(cp.arena_mut(), tv0, vp, vxs);
            let rhs = mk_list_fold(cp.arena_mut(), tv0, l0, nil0, step, vxs);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let cet = mk_cons(cp.arena_mut(), tv0, ve, vt);
        let u1 = cp.use_lemma(list_filter_unfold, unf_s, vec![], vec![(1, l0, cet)])?;
        let fc = cp_list_fold_cons(cp, nl, tv0, l0, nil0, step, ve, vt)?;
        let fold_t = mk_list_fold(cp.arena_mut(), tv0, l0, nil0, step, vt);
        let b1 = cp.beta_reduce_n(step, &[ve, fold_t])?;
        let u_t = cp.use_lemma(list_filter_unfold, unf_s, vec![], vec![(1, l0, vt)])?;
        let u_t_s = cp.sym(u_t)?;
        let pe = cp.arena_mut().mk_app(vp, ve);
        let r_pe = cp.refl(pe)?;
        let cons_e = {
            let cc = cp.arena_mut().mk_const(C_CONS, vec![tv0]);
            cp.arena_mut().mk_app(cc, ve)
        };
        let r_cons = cp.app_eq(cons_e, u_t_s)?;
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![l0]);
        let s_cond = cp.app_many_eq(cond_c, &[r_pe, r_cons, u_t_s])?;
        cp.trans_chain(&[u1, fc, b1, s_cond])
    })?;

    // LIST_MEM x (LIST_FILTER p xs) = (p x ∧ LIST_MEM x xs)
    let list_filter_mem = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let pty = cp.arena_mut().ty_fun(tv0, b);
        let vp = cp.arena_mut().mk_fvar(0, pty);
        let vx = cp.arena_mut().mk_fvar(1, tv0);
        let vxs = cp.arena_mut().mk_fvar(2, l0);
        let vh = cp.arena_mut().mk_fvar(3, tv0);
        let vt = cp.arena_mut().mk_fvar(4, l0);

        let pred_body = {
            let fxs = mk_list_filter(cp.arena_mut(), tv0, vp, vxs);
            let lhs = mk_list_mem(cp.arena_mut(), tv0, vx, fxs);
            let px = cp.arena_mut().mk_app(vp, vx);
            let mx = mk_list_mem(cp.arena_mut(), tv0, vx, vxs);
            let rhs = mk_c_and(cp.arena_mut(), px, mx);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let pred = mk_lam(cp.arena_mut(), 2, l0, pred_body);

        let mem_nil_s = {
            let zx = cp.arena_mut().mk_fvar(0, tv0);
            let n0 = mk_nil(cp.arena_mut(), tv0);
            let lhs = mk_list_mem(cp.arena_mut(), tv0, zx, n0);
            let cf = mk_c_false(cp.arena_mut());
            cp.arena_mut().mk_eq_typed(b, lhs, cf)
        };
        let mem_cons_s = {
            let zx = cp.arena_mut().mk_fvar(0, tv0);
            let ze = cp.arena_mut().mk_fvar(2, tv0);
            let zt = cp.arena_mut().mk_fvar(3, l0);
            let cet = mk_cons(cp.arena_mut(), tv0, ze, zt);
            let lhs = mk_list_mem(cp.arena_mut(), tv0, zx, cet);
            let eq = cp.arena_mut().mk_eq_typed(tv0, zx, ze);
            let mt = mk_list_mem(cp.arena_mut(), tv0, zx, zt);
            let rhs = mk_c_or(cp.arena_mut(), eq, mt);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let flt_nil_s = {
            let n0 = mk_nil(cp.arena_mut(), tv0);
            let lhs = mk_list_filter(cp.arena_mut(), tv0, vp, n0);
            cp.arena_mut().mk_eq_typed(l0, lhs, n0)
        };
        let flt_cons_s = {
            let ze = cp.arena_mut().mk_fvar(2, tv0);
            let zt = cp.arena_mut().mk_fvar(3, l0);
            let cet = mk_cons(cp.arena_mut(), tv0, ze, zt);
            let lhs = mk_list_filter(cp.arena_mut(), tv0, vp, cet);
            let pe = cp.arena_mut().mk_app(vp, ze);
            let ft = mk_list_filter(cp.arena_mut(), tv0, vp, zt);
            let cft = mk_cons(cp.arena_mut(), tv0, ze, ft);
            let rhs = mk_c_cond(cp.arena_mut(), l0, pe, cft, ft);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };

        // Base: []
        let base = {
            let fnil = cp.ref_thm(list_filter_nil, flt_nil_s);
            let mem_x = {
                let c = cp.arena_mut().mk_const(C_LIST_MEM, vec![tv0]);
                cp.arena_mut().mk_app(c, vx)
            };
            let s1 = cp.app_eq(mem_x, fnil)?;
            let mn = cp.use_lemma(list_mem_nil, mem_nil_s, vec![], vec![(0, tv0, vx)])?;
            let lhs_f = cp.trans(s1, mn)?;
            let px = cp.arena_mut().mk_app(vp, vx);
            let cf = mk_c_false(cp.arena_mut());
            let and_pf = mk_c_and(cp.arena_mut(), px, cf);
            let and_c = cp.arena_mut().mk_const0(holw_sdk::C_AND);
            let r_px = cp.refl(px)?;
            let rhs1 = cp.app2_eq(and_c, r_px, mn)?;
            // (px ∧ FALSE) = FALSE
            let fwd = {
                let h = cp.assume(and_pf);
                let r = cp.conj_r(l, h)?;
                cp.disch(l, and_pf, r)?
            };
            let bwd = {
                let h = cp.assume(cf);
                let r = cp.false_elim(l, h, and_pf)?;
                cp.disch(l, cf, r)?
            };
            let rhs2 = cp_bool_eq_iff(cp, l, and_pf, cf, fwd, bwd)?;
            let rhs_f = cp.trans(rhs1, rhs2)?;
            let rhs_f_s = cp.sym(rhs_f)?;
            cp.trans(lhs_f, rhs_f_s)?
        };

        // Step: vh :: vt
        let step = {
            let ft = mk_list_filter(cp.arena_mut(), tv0, vp, vt);
            let mft = mk_list_mem(cp.arena_mut(), tv0, vx, ft);
            let px = cp.arena_mut().mk_app(vp, vx);
            let mt = mk_list_mem(cp.arena_mut(), tv0, vx, vt);
            let rhs_t = mk_c_and(cp.arena_mut(), px, mt);
            let ih_tm = cp.arena_mut().mk_eq_typed(b, mft, rhs_t);
            let ih = cp.assume(ih_tm);

            let cht = mk_cons(cp.arena_mut(), tv0, vh, vt);
            let f_cht = mk_list_filter(cp.arena_mut(), tv0, vp, cht);
            let lhs_all = mk_list_mem(cp.arena_mut(), tv0, vx, f_cht);
            let m_cht = mk_list_mem(cp.arena_mut(), tv0, vx, cht);
            let rhs_all = mk_c_and(cp.arena_mut(), px, m_cht);
            let goal = cp.arena_mut().mk_eq_typed(b, lhs_all, rhs_all);

            let fc = cp.use_lemma(
                list_filter_cons,
                flt_cons_s,
                vec![],
                vec![(2, tv0, vh), (3, l0, vt)],
            )?;
            let mem_x = {
                let c = cp.arena_mut().mk_const(C_LIST_MEM, vec![tv0]);
                cp.arena_mut().mk_app(c, vx)
            };
            let m_fc = cp.app_eq(mem_x, fc)?;
            let mc_cht = cp.use_lemma(
                list_mem_cons,
                mem_cons_s,
                vec![],
                vec![(0, tv0, vx), (2, tv0, vh), (3, l0, vt)],
            )?;

            let ph = cp.arena_mut().mk_app(vp, vh);
            let eq_xh = cp.arena_mut().mk_eq_typed(tv0, vx, vh);
            let ch_ft = mk_cons(cp.arena_mut(), tv0, vh, ft);

            // Case split on `p vh` via excluded middle
            let em = cp.excluded_middle(l, ph);
            let not_ph = mk_c_not(cp.arena_mut(), ph);

            // Case 1: p vh holds
            let c_true = {
                let h_ph = cp.assume(ph);
                let ct_eq = cp_cond_of_true(cp, l, l0, h_ph, ch_ft, ft)?;
                let l1 = cp.app_eq(mem_x, ct_eq)?;
                let l2 = cp.use_lemma(
                    list_mem_cons,
                    mem_cons_s,
                    vec![],
                    vec![(0, tv0, vx), (2, tv0, vh), (3, l0, ft)],
                )?;
                let or_c = cp.arena_mut().mk_const0(crate::logic::C_OR);
                let r_eq = cp.refl(eq_xh)?;
                let l3 = cp.app2_eq(or_c, r_eq, ih)?;
                let lhs_eq = cp.trans_chain(&[m_fc, l1, l2, l3])?; // = eq_xh ∨ (px ∧ mt)

                let and_c = cp.arena_mut().mk_const0(holw_sdk::C_AND);
                let r_px = cp.refl(px)?;
                let rhs_eq = cp.app2_eq(and_c, r_px, mc_cht)?; // = px ∧ (eq_xh ∨ mt)

                let l_mid = mk_c_or(cp.arena_mut(), eq_xh, rhs_t);
                let or_em = mk_c_or(cp.arena_mut(), eq_xh, mt);
                let r_mid = mk_c_and(cp.arena_mut(), px, or_em);
                let fwd = {
                    let h = cp.assume(l_mid);
                    let d1 = {
                        let he = cp.assume(eq_xh);
                        let he_s = cp.sym(he)?;
                        let h_px = cp.subst_thm(5, tv0, {
                            let vz = cp.arena_mut().mk_fvar(5, tv0);
                            cp.arena_mut().mk_app(vp, vz)
                        }, he_s, h_ph)?;
                        let o = cp.or_intro_l(l, he, mt)?;
                        let res = cp.conj(l, h_px, o)?;
                        cp.disch(l, eq_xh, res)?
                    };
                    let d2 = {
                        let ha = cp.assume(rhs_t);
                        let h_px = cp.conj_l(l, ha)?;
                        let h_mt = cp.conj_r(l, ha)?;
                        let o = cp.or_intro_r(l, eq_xh, h_mt)?;
                        let res = cp.conj(l, h_px, o)?;
                        cp.disch(l, rhs_t, res)?
                    };
                    let r = cp.or_elim(l, h, d1, d2)?;
                    cp.disch(l, l_mid, r)?
                };
                let bwd = {
                    let h = cp.assume(r_mid);
                    let h_px = cp.conj_l(l, h)?;
                    let h_o = cp.conj_r(l, h)?;
                    let d1 = {
                        let he = cp.assume(eq_xh);
                        let r = cp.or_intro_l(l, he, rhs_t)?;
                        cp.disch(l, eq_xh, r)?
                    };
                    let d2 = {
                        let hm = cp.assume(mt);
                        let ha = cp.conj(l, h_px, hm)?;
                        let r = cp.or_intro_r(l, eq_xh, ha)?;
                        cp.disch(l, mt, r)?
                    };
                    let r = cp.or_elim(l, h_o, d1, d2)?;
                    cp.disch(l, r_mid, r)?
                };
                let mid_eq = cp_bool_eq_iff(cp, l, l_mid, r_mid, fwd, bwd)?;
                let rhs_eq_s = cp.sym(rhs_eq)?;
                let g = cp.trans_chain(&[lhs_eq, mid_eq, rhs_eq_s])?;
                cp.disch(l, ph, g)?
            };

            // Case 2: ¬(p vh)
            let c_false = {
                let h_nph = cp.assume(not_ph);
                let cf_eq = cp_cond_of_false(cp, l, l0, h_nph, ch_ft, ft)?;
                let l1 = cp.app_eq(mem_x, cf_eq)?;
                let lhs_eq = cp.trans_chain(&[m_fc, l1, ih])?; // = px ∧ mt

                let and_c = cp.arena_mut().mk_const0(holw_sdk::C_AND);
                let r_px = cp.refl(px)?;
                let rhs_eq = cp.app2_eq(and_c, r_px, mc_cht)?; // = px ∧ (eq_xh ∨ mt)

                let or_em = mk_c_or(cp.arena_mut(), eq_xh, mt);
                let r_mid = mk_c_and(cp.arena_mut(), px, or_em);
                let fwd = {
                    let h = cp.assume(rhs_t);
                    let h_px = cp.conj_l(l, h)?;
                    let h_mt = cp.conj_r(l, h)?;
                    let o = cp.or_intro_r(l, eq_xh, h_mt)?;
                    let r = cp.conj(l, h_px, o)?;
                    cp.disch(l, rhs_t, r)?
                };
                let bwd = {
                    let h = cp.assume(r_mid);
                    let h_px = cp.conj_l(l, h)?;
                    let h_o = cp.conj_r(l, h)?;
                    let d1 = {
                        let he = cp.assume(eq_xh);
                        let h_ph = cp.subst_thm(5, tv0, {
                            let vz = cp.arena_mut().mk_fvar(5, tv0);
                            cp.arena_mut().mk_app(vp, vz)
                        }, he, h_px)?;
                        let fls = cp.not_elim(l, h_nph, h_ph)?;
                        let r = cp.false_elim(l, fls, rhs_t)?;
                        cp.disch(l, eq_xh, r)?
                    };
                    let d2 = {
                        let hm = cp.assume(mt);
                        let r = cp.conj(l, h_px, hm)?;
                        cp.disch(l, mt, r)?
                    };
                    let r = cp.or_elim(l, h_o, d1, d2)?;
                    cp.disch(l, r_mid, r)?
                };
                let mid_eq = cp_bool_eq_iff(cp, l, rhs_t, r_mid, fwd, bwd)?;
                let rhs_eq_s = cp.sym(rhs_eq)?;
                let g = cp.trans_chain(&[lhs_eq, mid_eq, rhs_eq_s])?;
                cp.disch(l, not_ph, g)?
            };

            let _ = goal;
            let body = cp.or_elim(l, em, c_true, c_false)?;
            let imp = cp.disch(l, ih_tm, body)?;
            cp.forall_intro_many(l, &[(3, tv0), (4, l0)], imp)?
        };

        let all = cp.list_ind(nl, tv0, pred, base, step)?;
        cp.forall_elim(l, all, vxs)
    })?;

    // 3. LIST_HEAD_OPT, LIST_HEAD_OR, LIST_TAIL
    let list_head_opt_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let tv0 = a.ty_var(0);
        let l0 = ty_list(a, tv0);
        let o0 = ty_option(a, tv0);
        let vxs = a.mk_fvar(0, l0);
        let vh = a.mk_fvar(1, tv0);
        let vacc = a.mk_fvar(2, o0);
        let sh = mk_some(a, tv0, vh);
        let step = mk_lam_many(a, &[(1, tv0), (2, o0)], sh);
        let nn = mk_none(a, tv0);
        let body = mk_list_fold(a, tv0, o0, nn, step, vxs);
        Ok(mk_lam(a, 0, l0, body))
    };
    let list_head_opt_def = admit_def_const_safe(
        core,
        C_LIST_HEAD_OPT,
        1,
        register_posix_disk_sigs,
        list_head_opt_rhs,
    )?;
    let list_head_opt_unfold = admit_unfold_safe(
        core,
        C_LIST_HEAD_OPT,
        1,
        list_head_opt_def,
        |a| {
            let tv0 = a.ty_var(0);
            vec![ty_list(a, tv0)]
        },
        register_posix_disk_sigs,
        list_head_opt_rhs,
    )?;

    let list_head_opt_nil = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let o0 = ty_option(cp.arena_mut(), tv0);
        let vxs = cp.arena_mut().mk_fvar(0, l0);
        let vh = cp.arena_mut().mk_fvar(1, tv0);
        let vacc = cp.arena_mut().mk_fvar(2, o0);
        let sh = mk_some(cp.arena_mut(), tv0, vh);
        let step = mk_lam_many(cp.arena_mut(), &[(1, tv0), (2, o0)], sh);
        let nn = mk_none(cp.arena_mut(), tv0);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let unf_s = {
            let lhs = mk_list_head_opt(cp.arena_mut(), tv0, vxs);
            let rhs = mk_list_fold(cp.arena_mut(), tv0, o0, nn, step, vxs);
            cp.arena_mut().mk_eq_typed(o0, lhs, rhs)
        };
        let u = cp.use_lemma(list_head_opt_unfold, unf_s, vec![], vec![(0, l0, nil0)])?;
        let fnil = cp_list_fold_nil(cp, nl, tv0, o0, nn, step)?;
        cp.trans(u, fnil)
    })?;

    let list_head_opt_cons = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let o0 = ty_option(cp.arena_mut(), tv0);
        let vxs = cp.arena_mut().mk_fvar(0, l0);
        let ve = cp.arena_mut().mk_fvar(1, tv0);
        let vt = cp.arena_mut().mk_fvar(2, l0);
        let vh = cp.arena_mut().mk_fvar(3, tv0);
        let vacc = cp.arena_mut().mk_fvar(4, o0);
        let sh = mk_some(cp.arena_mut(), tv0, vh);
        let step = mk_lam_many(cp.arena_mut(), &[(3, tv0), (4, o0)], sh);
        let nn = mk_none(cp.arena_mut(), tv0);
        let unf_s = {
            let lhs = mk_list_head_opt(cp.arena_mut(), tv0, vxs);
            let rhs = mk_list_fold(cp.arena_mut(), tv0, o0, nn, step, vxs);
            cp.arena_mut().mk_eq_typed(o0, lhs, rhs)
        };
        let cet = mk_cons(cp.arena_mut(), tv0, ve, vt);
        let u = cp.use_lemma(list_head_opt_unfold, unf_s, vec![], vec![(0, l0, cet)])?;
        let fc = cp_list_fold_cons(cp, nl, tv0, o0, nn, step, ve, vt)?;
        let fold_t = mk_list_fold(cp.arena_mut(), tv0, o0, nn, step, vt);
        let b1 = cp.beta_reduce_n(step, &[ve, fold_t])?;
        cp.trans_chain(&[u, fc, b1])
    })?;

    let list_head_or_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let tv0 = a.ty_var(0);
        let l0 = ty_list(a, tv0);
        let vd = a.mk_fvar(0, tv0);
        let vxs = a.mk_fvar(1, l0);
        let vh = a.mk_fvar(2, tv0);
        let vacc = a.mk_fvar(3, tv0);
        let step = mk_lam_many(a, &[(2, tv0), (3, tv0)], vh);
        let body = mk_list_fold(a, tv0, tv0, vd, step, vxs);
        Ok(mk_lam_many(a, &[(0, tv0), (1, l0)], body))
    };
    let list_head_or_def = admit_def_const_safe(
        core,
        C_LIST_HEAD_OR,
        1,
        register_posix_disk_sigs,
        list_head_or_rhs,
    )?;
    let list_head_or_unfold = admit_unfold_safe(
        core,
        C_LIST_HEAD_OR,
        1,
        list_head_or_def,
        |a| {
            let tv0 = a.ty_var(0);
            vec![tv0, ty_list(a, tv0)]
        },
        register_posix_disk_sigs,
        list_head_or_rhs,
    )?;

    let list_head_or_nil = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let vd = cp.arena_mut().mk_fvar(0, tv0);
        let vxs = cp.arena_mut().mk_fvar(1, l0);
        let vh = cp.arena_mut().mk_fvar(2, tv0);
        let vacc = cp.arena_mut().mk_fvar(3, tv0);
        let step = mk_lam_many(cp.arena_mut(), &[(2, tv0), (3, tv0)], vh);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let unf_s = {
            let lhs = mk_list_head_or(cp.arena_mut(), tv0, vd, vxs);
            let rhs = mk_list_fold(cp.arena_mut(), tv0, tv0, vd, step, vxs);
            cp.arena_mut().mk_eq_typed(tv0, lhs, rhs)
        };
        let u = cp.use_lemma(list_head_or_unfold, unf_s, vec![], vec![(1, l0, nil0)])?;
        let fnil = cp_list_fold_nil(cp, nl, tv0, tv0, vd, step)?;
        cp.trans(u, fnil)
    })?;

    let list_head_or_cons = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let vd = cp.arena_mut().mk_fvar(0, tv0);
        let vxs = cp.arena_mut().mk_fvar(1, l0);
        let ve = cp.arena_mut().mk_fvar(2, tv0);
        let vt = cp.arena_mut().mk_fvar(3, l0);
        let vh = cp.arena_mut().mk_fvar(4, tv0);
        let vacc = cp.arena_mut().mk_fvar(5, tv0);
        let step = mk_lam_many(cp.arena_mut(), &[(4, tv0), (5, tv0)], vh);
        let unf_s = {
            let lhs = mk_list_head_or(cp.arena_mut(), tv0, vd, vxs);
            let rhs = mk_list_fold(cp.arena_mut(), tv0, tv0, vd, step, vxs);
            cp.arena_mut().mk_eq_typed(tv0, lhs, rhs)
        };
        let cet = mk_cons(cp.arena_mut(), tv0, ve, vt);
        let u = cp.use_lemma(list_head_or_unfold, unf_s, vec![], vec![(1, l0, cet)])?;
        let fc = cp_list_fold_cons(cp, nl, tv0, tv0, vd, step, ve, vt)?;
        let fold_t = mk_list_fold(cp.arena_mut(), tv0, tv0, vd, step, vt);
        let b1 = cp.beta_reduce_n(step, &[ve, fold_t])?;
        cp.trans_chain(&[u, fc, b1])
    })?;

    // LIST_TAIL xs := SND (LIST_FOLD (PAIR [] []) (λh p. PAIR (CONS h (FST p)) (FST p)) xs)
    let list_tail_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let tv0 = a.ty_var(0);
        let l0 = ty_list(a, tv0);
        let pl = ty_pair(a, l0, l0);
        let vxs = a.mk_fvar(0, l0);
        let vh = a.mk_fvar(1, tv0);
        let vp = a.mk_fvar(2, pl);
        let nil0 = mk_nil(a, tv0);
        let base = mk_pair(a, l0, l0, nil0, nil0);
        let fp = mk_fst(a, l0, l0, vp);
        let ch = mk_cons(a, tv0, vh, fp);
        let sb = mk_pair(a, l0, l0, ch, fp);
        let step = mk_lam_many(a, &[(1, tv0), (2, pl)], sb);
        let fld = mk_list_fold(a, tv0, pl, base, step, vxs);
        let body = mk_snd(a, l0, l0, fld);
        Ok(mk_lam(a, 0, l0, body))
    };
    let list_tail_def =
        admit_def_const_safe(core, C_LIST_TAIL, 1, register_posix_disk_sigs, list_tail_rhs)?;
    let list_tail_unfold = admit_unfold_safe(
        core,
        C_LIST_TAIL,
        1,
        list_tail_def,
        |a| {
            let tv0 = a.ty_var(0);
            vec![ty_list(a, tv0)]
        },
        register_posix_disk_sigs,
        list_tail_rhs,
    )?;

    let list_tail_nil = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let pl = ty_pair(cp.arena_mut(), l0, l0);
        let vxs = cp.arena_mut().mk_fvar(0, l0);
        let vh = cp.arena_mut().mk_fvar(1, tv0);
        let vp = cp.arena_mut().mk_fvar(2, pl);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let base = mk_pair(cp.arena_mut(), l0, l0, nil0, nil0);
        let fp = mk_fst(cp.arena_mut(), l0, l0, vp);
        let ch = mk_cons(cp.arena_mut(), tv0, vh, fp);
        let sb = mk_pair(cp.arena_mut(), l0, l0, ch, fp);
        let step = mk_lam_many(cp.arena_mut(), &[(1, tv0), (2, pl)], sb);
        let unf_s = {
            let lhs = mk_list_tail(cp.arena_mut(), tv0, vxs);
            let fld = mk_list_fold(cp.arena_mut(), tv0, pl, base, step, vxs);
            let rhs = mk_snd(cp.arena_mut(), l0, l0, fld);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let u = cp.use_lemma(list_tail_unfold, unf_s, vec![], vec![(0, l0, nil0)])?;
        let fnil = cp_list_fold_nil(cp, nl, tv0, pl, base, step)?;
        let snd_c = cp.arena_mut().mk_const(crate::logic::C_SND, vec![l0, l0]);
        let s1 = cp.app_eq(snd_c, fnil)?;
        let s2 = cp.snd_pair(l, l0, l0, nil0, nil0)?;
        cp.trans_chain(&[u, s1, s2])
    })?;

    let list_tail_cons = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let pl = ty_pair(cp.arena_mut(), l0, l0);
        let vxs = cp.arena_mut().mk_fvar(0, l0);
        let ve = cp.arena_mut().mk_fvar(1, tv0);
        let vt = cp.arena_mut().mk_fvar(2, l0);
        let vh = cp.arena_mut().mk_fvar(3, tv0);
        let vp = cp.arena_mut().mk_fvar(4, pl);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let base = mk_pair(cp.arena_mut(), l0, l0, nil0, nil0);
        let fp = mk_fst(cp.arena_mut(), l0, l0, vp);
        let ch = mk_cons(cp.arena_mut(), tv0, vh, fp);
        let sb = mk_pair(cp.arena_mut(), l0, l0, ch, fp);
        let step = mk_lam_many(cp.arena_mut(), &[(3, tv0), (4, pl)], sb);

        // Helper by list_ind: FST (LIST_FOLD base step xs) = xs
        let fst_id = {
            let vz = cp.arena_mut().mk_fvar(5, l0);
            let pbody = {
                let fld = mk_list_fold(cp.arena_mut(), tv0, pl, base, step, vz);
                let lhs = mk_fst(cp.arena_mut(), l0, l0, fld);
                cp.arena_mut().mk_eq_typed(l0, lhs, vz)
            };
            let pred = mk_lam(cp.arena_mut(), 5, l0, pbody);
            let fst_c = cp.arena_mut().mk_const(crate::logic::C_FST, vec![l0, l0]);
            let b0 = {
                let fnil = cp_list_fold_nil(cp, nl, tv0, pl, base, step)?;
                let s1 = cp.app_eq(fst_c, fnil)?;
                let s2 = cp.fst_pair(l, l0, l0, nil0, nil0)?;
                cp.trans(s1, s2)?
            };
            let s0 = {
                let za = cp.arena_mut().mk_fvar(6, tv0);
                let zb = cp.arena_mut().mk_fvar(7, l0);
                let fld_b = mk_list_fold(cp.arena_mut(), tv0, pl, base, step, zb);
                let fst_b = mk_fst(cp.arena_mut(), l0, l0, fld_b);
                let ih_tm = cp.arena_mut().mk_eq_typed(l0, fst_b, zb);
                let ih = cp.assume(ih_tm);
                let fc = cp_list_fold_cons(cp, nl, tv0, pl, base, step, za, zb)?;
                let br = cp.beta_reduce_n(step, &[za, fld_b])?;
                let t1 = cp.trans(fc, br)?;
                let t2 = cp.app_eq(fst_c, t1)?;
                let c_za = mk_cons(cp.arena_mut(), tv0, za, fst_b);
                let t3 = cp.fst_pair(l, l0, l0, c_za, fst_b)?;
                let cons_za = {
                    let cc = cp.arena_mut().mk_const(C_CONS, vec![tv0]);
                    cp.arena_mut().mk_app(cc, za)
                };
                let t4 = cp.app_eq(cons_za, ih)?;
                let eq = cp.trans_chain(&[t2, t3, t4])?;
                let imp = cp.disch(l, ih_tm, eq)?;
                cp.forall_intro_many(l, &[(6, tv0), (7, l0)], imp)?
            };
            let all = cp.list_ind(nl, tv0, pred, b0, s0)?;
            cp.forall_elim(l, all, vt)?
        };

        let unf_s = {
            let lhs = mk_list_tail(cp.arena_mut(), tv0, vxs);
            let fld = mk_list_fold(cp.arena_mut(), tv0, pl, base, step, vxs);
            let rhs = mk_snd(cp.arena_mut(), l0, l0, fld);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let cet = mk_cons(cp.arena_mut(), tv0, ve, vt);
        let u = cp.use_lemma(list_tail_unfold, unf_s, vec![], vec![(0, l0, cet)])?;
        let fc = cp_list_fold_cons(cp, nl, tv0, pl, base, step, ve, vt)?;
        let fld_t = mk_list_fold(cp.arena_mut(), tv0, pl, base, step, vt);
        let br = cp.beta_reduce_n(step, &[ve, fld_t])?;
        let t1 = cp.trans(fc, br)?;
        let snd_c = cp.arena_mut().mk_const(crate::logic::C_SND, vec![l0, l0]);
        let t2 = cp.app_eq(snd_c, t1)?;
        let fst_t = mk_fst(cp.arena_mut(), l0, l0, fld_t);
        let c_et = mk_cons(cp.arena_mut(), tv0, ve, fst_t);
        let t3 = cp.snd_pair(l, l0, l0, c_et, fst_t)?;
        cp.trans_chain(&[u, t2, t3, fst_id])
    })?;

    // 4. LIST_REPLICATE n x := NAT_REC [] (λk acc. CONS x acc) n
    let list_replicate_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let l0 = ty_list(a, tv0);
        let vn = a.mk_fvar(0, nat);
        let vx = a.mk_fvar(1, tv0);
        let vk = a.mk_fvar(2, nat);
        let vacc = a.mk_fvar(3, l0);
        let nil0 = mk_nil(a, tv0);
        let step = mk_lam_many(a, &[(2, nat), (3, l0)], mk_cons(a, tv0, vx, vacc));
        let body = mk_nat_rec(a, l0, nil0, step, vn);
        Ok(mk_lam_many(a, &[(0, nat), (1, tv0)], body))
    };
    let list_replicate_def = admit_def_const_safe(
        core,
        C_LIST_REPLICATE,
        1,
        register_posix_disk_sigs,
        list_replicate_rhs,
    )?;
    let list_replicate_unfold = admit_unfold_safe(
        core,
        C_LIST_REPLICATE,
        1,
        list_replicate_def,
        |a| vec![ty_nat(a), a.ty_var(0)],
        register_posix_disk_sigs,
        list_replicate_rhs,
    )?;

    let list_replicate_zero = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vx = cp.arena_mut().mk_fvar(1, tv0);
        let vk = cp.arena_mut().mk_fvar(2, nat);
        let vacc = cp.arena_mut().mk_fvar(3, l0);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let step = mk_lam_many(
            cp.arena_mut(),
            &[(2, nat), (3, l0)],
            mk_cons(cp.arena_mut(), tv0, vx, vacc),
        );
        let nz = mk_nat_zero(cp.arena_mut());
        let unf_s = {
            let lhs = mk_list_replicate(cp.arena_mut(), tv0, vn, vx);
            let rhs = mk_nat_rec(cp.arena_mut(), l0, nil0, step, vn);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let u = cp.use_lemma(list_replicate_unfold, unf_s, vec![], vec![(0, nat, nz)])?;
        let rz = cp.nat_rec_zero(na, l0, nil0, step)?;
        cp.trans(u, rz)
    })?;

    let list_replicate_suc = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vx = cp.arena_mut().mk_fvar(1, tv0);
        let vk = cp.arena_mut().mk_fvar(2, nat);
        let vacc = cp.arena_mut().mk_fvar(3, l0);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let step = mk_lam_many(
            cp.arena_mut(),
            &[(2, nat), (3, l0)],
            mk_cons(cp.arena_mut(), tv0, vx, vacc),
        );
        let sn = mk_nat_suc(cp.arena_mut(), vn);
        let unf_s = {
            let lhs = mk_list_replicate(cp.arena_mut(), tv0, vn, vx);
            let rhs = mk_nat_rec(cp.arena_mut(), l0, nil0, step, vn);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let u1 = cp.use_lemma(list_replicate_unfold, unf_s, vec![], vec![(0, nat, sn)])?;
        let rs = cp.nat_rec_suc(na, l0, nil0, step, vn)?;
        let rec_n = mk_nat_rec(cp.arena_mut(), l0, nil0, step, vn);
        let br = cp.beta_reduce_n(step, &[vn, rec_n])?;
        let u_n = cp.ref_thm(list_replicate_unfold, unf_s);
        let u_n_s = cp.sym(u_n)?;
        let cons_x = {
            let cc = cp.arena_mut().mk_const(C_CONS, vec![tv0]);
            cp.arena_mut().mk_app(cc, vx)
        };
        let c_eq = cp.app_eq(cons_x, u_n_s)?;
        cp.trans_chain(&[u1, rs, br, c_eq])
    })?;

    let list_len_replicate = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vx = cp.arena_mut().mk_fvar(1, tv0);
        let vk = cp.arena_mut().mk_fvar(2, nat);
        let pbody = {
            let rep = mk_list_replicate(cp.arena_mut(), tv0, vn, vx);
            let lhs = mk_list_len(cp.arena_mut(), tv0, rep);
            cp.arena_mut().mk_eq_typed(nat, lhs, vn)
        };
        let pred = mk_lam(cp.arena_mut(), 0, nat, pbody);
        let len_c = cp.arena_mut().mk_const(C_LIST_LEN, vec![tv0]);
        let base = {
            let nz = mk_nat_zero(cp.arena_mut());
            let rz_s = {
                let lhs = mk_list_replicate(cp.arena_mut(), tv0, nz, vx);
                let rhs = mk_nil(cp.arena_mut(), tv0);
                cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
            };
            let rz = cp.ref_thm(list_replicate_zero, rz_s);
            let s1 = cp.app_eq(len_c, rz)?;
            let s2 = cp_list_len_nil(cp, na, tv0)?;
            cp.trans(s1, s2)?
        };
        let step = {
            let rep_k = mk_list_replicate(cp.arena_mut(), tv0, vk, vx);
            let ih_tm = cp.arena_mut().mk_eq_typed(nat, mk_list_len(cp.arena_mut(), tv0, rep_k), vk);
            let ih = cp.assume(ih_tm);
            let rs_s = {
                let sn = mk_nat_suc(cp.arena_mut(), vn);
                let lhs = mk_list_replicate(cp.arena_mut(), tv0, sn, vx);
                let rhs = mk_cons(cp.arena_mut(), tv0, vx, mk_list_replicate(cp.arena_mut(), tv0, vn, vx));
                cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
            };
            let rs = cp.use_lemma(list_replicate_suc, rs_s, vec![], vec![(0, nat, vk)])?;
            let s1 = cp.app_eq(len_c, rs)?;
            let s2 = cp_list_len_cons(cp, na, tv0, vx, rep_k)?;
            let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
            let s3 = cp.app_eq(suc_c, ih)?;
            let eq = cp.trans_chain(&[s1, s2, s3])?;
            let imp = cp.disch(l, ih_tm, eq)?;
            cp.forall_intro(l, 2, nat, imp)?
        };
        let all = cp.nat_ind(nl, pred, base, step)?;
        cp.forall_elim(l, all, vn)
    })?;

    // 5. LIST_TAKE n xs & LIST_DROP n xs via NAT_REC
    let list_take_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let l0 = ty_list(a, tv0);
        let ll = a.ty_fun(l0, l0);
        let vn = a.mk_fvar(0, nat);
        let vxs = a.mk_fvar(1, l0);
        let vk = a.mk_fvar(2, nat);
        let vrec = a.mk_fvar(3, ll);
        let vys = a.mk_fvar(4, l0);
        let vh = a.mk_fvar(5, tv0);
        let nil0 = mk_nil(a, tv0);
        let base_fn = mk_lam(a, 4, l0, nil0);
        let hopt = mk_list_head_opt(a, tv0, vys);
        let tail_y = mk_list_tail(a, tv0, vys);
        let rec_tail = a.mk_app(vrec, tail_y);
        let on_some = mk_lam(a, 5, tv0, mk_cons(a, tv0, vh, rec_tail));
        let oc = mk_opt_case(a, tv0, l0, hopt, nil0, on_some);
        let step_fn = mk_lam_many(a, &[(2, nat), (3, ll), (4, l0)], oc);
        let rec_n = mk_nat_rec(a, ll, base_fn, step_fn, vn);
        let body = a.mk_app(rec_n, vxs);
        Ok(mk_lam_many(a, &[(0, nat), (1, l0)], body))
    };
    let list_take_def =
        admit_def_const_safe(core, C_LIST_TAKE, 1, register_posix_disk_sigs, list_take_rhs)?;
    let list_take_unfold = admit_unfold_safe(
        core,
        C_LIST_TAKE,
        1,
        list_take_def,
        |a| {
            let tv0 = a.ty_var(0);
            vec![ty_nat(a), ty_list(a, tv0)]
        },
        register_posix_disk_sigs,
        list_take_rhs,
    )?;

    let list_take_zero = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let ll = cp.arena_mut().ty_fun(l0, l0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vxs = cp.arena_mut().mk_fvar(1, l0);
        let vk = cp.arena_mut().mk_fvar(2, nat);
        let vrec = cp.arena_mut().mk_fvar(3, ll);
        let vys = cp.arena_mut().mk_fvar(4, l0);
        let vh = cp.arena_mut().mk_fvar(5, tv0);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let base_fn = mk_lam(cp.arena_mut(), 4, l0, nil0);
        let hopt = mk_list_head_opt(cp.arena_mut(), tv0, vys);
        let tail_y = mk_list_tail(cp.arena_mut(), tv0, vys);
        let rec_tail = cp.arena_mut().mk_app(vrec, tail_y);
        let on_some = mk_lam(cp.arena_mut(), 5, tv0, mk_cons(cp.arena_mut(), tv0, vh, rec_tail));
        let oc = mk_opt_case(cp.arena_mut(), tv0, l0, hopt, nil0, on_some);
        let step_fn = mk_lam_many(cp.arena_mut(), &[(2, nat), (3, ll), (4, l0)], oc);
        let nz = mk_nat_zero(cp.arena_mut());
        let unf_s = {
            let lhs = mk_list_take(cp.arena_mut(), tv0, vn, vxs);
            let rec_n = mk_nat_rec(cp.arena_mut(), ll, base_fn, step_fn, vn);
            let rhs = cp.arena_mut().mk_app(rec_n, vxs);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let u = cp.use_lemma(list_take_unfold, unf_s, vec![], vec![(0, nat, nz)])?;
        let rz = cp.nat_rec_zero(na, ll, base_fn, step_fn)?;
        let r_xs = cp.refl(vxs)?;
        let s1 = cp.mk_comb(rz, r_xs)?;
        let s2 = cp.beta(base_fn, vxs)?;
        cp.trans_chain(&[u, s1, s2])
    })?;

    let list_take_suc_cons = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let ll = cp.arena_mut().ty_fun(l0, l0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vxs = cp.arena_mut().mk_fvar(1, l0);
        let ve = cp.arena_mut().mk_fvar(2, tv0);
        let vt = cp.arena_mut().mk_fvar(3, l0);
        let vk = cp.arena_mut().mk_fvar(4, nat);
        let vrec = cp.arena_mut().mk_fvar(5, ll);
        let vys = cp.arena_mut().mk_fvar(6, l0);
        let vh = cp.arena_mut().mk_fvar(7, tv0);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let base_fn = mk_lam(cp.arena_mut(), 6, l0, nil0);
        let hopt = mk_list_head_opt(cp.arena_mut(), tv0, vys);
        let tail_y = mk_list_tail(cp.arena_mut(), tv0, vys);
        let rec_tail = cp.arena_mut().mk_app(vrec, tail_y);
        let on_some = mk_lam(cp.arena_mut(), 7, tv0, mk_cons(cp.arena_mut(), tv0, vh, rec_tail));
        let oc = mk_opt_case(cp.arena_mut(), tv0, l0, hopt, nil0, on_some);
        let step_fn = mk_lam_many(cp.arena_mut(), &[(4, nat), (5, ll), (6, l0)], oc);
        let unf_s = {
            let lhs = mk_list_take(cp.arena_mut(), tv0, vn, vxs);
            let rec_n = mk_nat_rec(cp.arena_mut(), ll, base_fn, step_fn, vn);
            let rhs = cp.arena_mut().mk_app(rec_n, vxs);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let sn = mk_nat_suc(cp.arena_mut(), vn);
        let cet = mk_cons(cp.arena_mut(), tv0, ve, vt);
        let u1 = cp.use_lemma(list_take_unfold, unf_s, vec![], vec![(0, nat, sn), (1, l0, cet)])?;
        let rs = cp.nat_rec_suc(na, ll, base_fn, step_fn, vn)?;
        let r_cet = cp.refl(cet)?;
        let s1 = cp.mk_comb(rs, r_cet)?;
        let rec_n = mk_nat_rec(cp.arena_mut(), ll, base_fn, step_fn, vn);
        let br = cp.beta_reduce_n(step_fn, &[vn, rec_n, cet])?;

        // Rewrite HEAD_OPT (ve :: vt) = SOME ve and TAIL (ve :: vt) = vt
        let ho_s = {
            let o0 = ty_option(cp.arena_mut(), tv0);
            let ze = cp.arena_mut().mk_fvar(1, tv0);
            let zt = cp.arena_mut().mk_fvar(2, l0);
            let lhs = mk_list_head_opt(cp.arena_mut(), tv0, mk_cons(cp.arena_mut(), tv0, ze, zt));
            let rhs = mk_some(cp.arena_mut(), tv0, ze);
            cp.arena_mut().mk_eq_typed(o0, lhs, rhs)
        };
        let ho = cp.use_lemma(list_head_opt_cons, ho_s, vec![], vec![(1, tv0, ve), (2, l0, vt)])?;
        let tail_cet = mk_list_tail(cp.arena_mut(), tv0, cet);
        let rec_tail_cet = cp.arena_mut().mk_app(rec_n, tail_cet);
        let on_some_cet = mk_lam(
            cp.arena_mut(),
            7,
            tv0,
            mk_cons(cp.arena_mut(), tv0, vh, rec_tail_cet),
        );
        let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![tv0, l0]);
        let r_nil = cp.refl(nil0)?;
        let r_os = cp.refl(on_some_cet)?;
        let s_ho = cp.app_many_eq(oc_c, &[ho, r_nil, r_os])?;
        let s_ocs = cp_opt_case_some(cp, na, tv0, l0, ve, nil0, on_some_cet)?;
        let s_bos = cp.beta(on_some_cet, ve)?;

        let tc_s = {
            let ze = cp.arena_mut().mk_fvar(1, tv0);
            let zt = cp.arena_mut().mk_fvar(2, l0);
            let lhs = mk_list_tail(cp.arena_mut(), tv0, mk_cons(cp.arena_mut(), tv0, ze, zt));
            cp.arena_mut().mk_eq_typed(l0, lhs, zt)
        };
        let tc = cp.use_lemma(list_tail_cons, tc_s, vec![], vec![(1, tv0, ve), (2, l0, vt)])?;
        let s_rt = cp.app_eq(rec_n, tc)?;
        let u_t = cp.use_lemma(list_take_unfold, unf_s, vec![], vec![(1, l0, vt)])?;
        let u_t_s = cp.sym(u_t)?;
        let s_tk = cp.trans(s_rt, u_t_s)?;
        let cons_e = {
            let cc = cp.arena_mut().mk_const(C_CONS, vec![tv0]);
            cp.arena_mut().mk_app(cc, ve)
        };
        let s_fin = cp.app_eq(cons_e, s_tk)?;
        cp.trans_chain(&[u1, s1, br, s_ho, s_ocs, s_bos, s_fin])
    })?;

    let list_take_append_len = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let vxs = cp.arena_mut().mk_fvar(0, l0);
        let vys = cp.arena_mut().mk_fvar(1, l0);
        let vh = cp.arena_mut().mk_fvar(2, tv0);
        let vt = cp.arena_mut().mk_fvar(3, l0);
        let pbody = {
            let len_x = mk_list_len(cp.arena_mut(), tv0, vxs);
            let app = mk_append(cp.arena_mut(), tv0, vxs, vys);
            let lhs = mk_list_take(cp.arena_mut(), tv0, len_x, app);
            cp.arena_mut().mk_eq_typed(l0, lhs, vxs)
        };
        let pred = mk_lam(cp.arena_mut(), 0, l0, pbody);
        let take_c = cp.arena_mut().mk_const(C_LIST_TAKE, vec![tv0]);

        let base = {
            let ln = cp_list_len_nil(cp, na, tv0)?;
            let an = cp_append_nil(cp, nl, tv0, vys)?;
            let s1 = cp.app2_eq(take_c, ln, an)?;
            let tz_s = {
                let zxs = cp.arena_mut().mk_fvar(1, l0);
                let nz = mk_nat_zero(cp.arena_mut());
                let lhs = mk_list_take(cp.arena_mut(), tv0, nz, zxs);
                let rhs = mk_nil(cp.arena_mut(), tv0);
                cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
            };
            let tz = cp.use_lemma(list_take_zero, tz_s, vec![], vec![(1, l0, vys)])?;
            cp.trans(s1, tz)?
        };
        let step = {
            let len_t = mk_list_len(cp.arena_mut(), tv0, vt);
            let app_t = mk_append(cp.arena_mut(), tv0, vt, vys);
            let ih_tm = cp.arena_mut().mk_eq_typed(l0, mk_list_take(cp.arena_mut(), tv0, len_t, app_t), vt);
            let ih = cp.assume(ih_tm);
            let lc = cp_list_len_cons(cp, na, tv0, vh, vt)?;
            let ac = cp_append_cons(cp, nl, tv0, vh, vt, vys)?;
            let s1 = cp.app2_eq(take_c, lc, ac)?;
            let tsc_s = {
                let zn = cp.arena_mut().mk_fvar(0, nat);
                let ze = cp.arena_mut().mk_fvar(2, tv0);
                let zt = cp.arena_mut().mk_fvar(3, l0);
                let sn = mk_nat_suc(cp.arena_mut(), zn);
                let cet = mk_cons(cp.arena_mut(), tv0, ze, zt);
                let lhs = mk_list_take(cp.arena_mut(), tv0, sn, cet);
                let rhs = mk_cons(cp.arena_mut(), tv0, ze, mk_list_take(cp.arena_mut(), tv0, zn, zt));
                cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
            };
            let s2 = cp.use_lemma(
                list_take_suc_cons,
                tsc_s,
                vec![],
                vec![(0, nat, len_t), (2, tv0, vh), (3, l0, app_t)],
            )?;
            let cons_h = {
                let cc = cp.arena_mut().mk_const(C_CONS, vec![tv0]);
                cp.arena_mut().mk_app(cc, vh)
            };
            let s3 = cp.app_eq(cons_h, ih)?;
            let eq = cp.trans_chain(&[s1, s2, s3])?;
            let imp = cp.disch(l, ih_tm, eq)?;
            cp.forall_intro_many(l, &[(2, tv0), (3, l0)], imp)?
        };
        let all = cp.list_ind(nl, tv0, pred, base, step)?;
        cp.forall_elim(l, all, vxs)
    })?;

    // LIST_DROP n xs := NAT_REC (λys. ys) (λk rec ys. rec (LIST_TAIL ys)) n xs
    let list_drop_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let l0 = ty_list(a, tv0);
        let ll = a.ty_fun(l0, l0);
        let vn = a.mk_fvar(0, nat);
        let vxs = a.mk_fvar(1, l0);
        let vk = a.mk_fvar(2, nat);
        let vrec = a.mk_fvar(3, ll);
        let vys = a.mk_fvar(4, l0);
        let base_fn = mk_lam(a, 4, l0, vys);
        let tail_y = mk_list_tail(a, tv0, vys);
        let step_fn = mk_lam_many(a, &[(2, nat), (3, ll), (4, l0)], a.mk_app(vrec, tail_y));
        let rec_n = mk_nat_rec(a, ll, base_fn, step_fn, vn);
        let body = a.mk_app(rec_n, vxs);
        Ok(mk_lam_many(a, &[(0, nat), (1, l0)], body))
    };
    let list_drop_def =
        admit_def_const_safe(core, C_LIST_DROP, 1, register_posix_disk_sigs, list_drop_rhs)?;
    let list_drop_unfold = admit_unfold_safe(
        core,
        C_LIST_DROP,
        1,
        list_drop_def,
        |a| {
            let tv0 = a.ty_var(0);
            vec![ty_nat(a), ty_list(a, tv0)]
        },
        register_posix_disk_sigs,
        list_drop_rhs,
    )?;

    let list_drop_zero = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let ll = cp.arena_mut().ty_fun(l0, l0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vxs = cp.arena_mut().mk_fvar(1, l0);
        let vk = cp.arena_mut().mk_fvar(2, nat);
        let vrec = cp.arena_mut().mk_fvar(3, ll);
        let vys = cp.arena_mut().mk_fvar(4, l0);
        let base_fn = mk_lam(cp.arena_mut(), 4, l0, vys);
        let tail_y = mk_list_tail(cp.arena_mut(), tv0, vys);
        let step_fn = mk_lam_many(
            cp.arena_mut(),
            &[(2, nat), (3, ll), (4, l0)],
            cp.arena_mut().mk_app(vrec, tail_y),
        );
        let nz = mk_nat_zero(cp.arena_mut());
        let unf_s = {
            let lhs = mk_list_drop(cp.arena_mut(), tv0, vn, vxs);
            let rec_n = mk_nat_rec(cp.arena_mut(), ll, base_fn, step_fn, vn);
            let rhs = cp.arena_mut().mk_app(rec_n, vxs);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let u = cp.use_lemma(list_drop_unfold, unf_s, vec![], vec![(0, nat, nz)])?;
        let rz = cp.nat_rec_zero(na, ll, base_fn, step_fn)?;
        let r_xs = cp.refl(vxs)?;
        let s1 = cp.mk_comb(rz, r_xs)?;
        let s2 = cp.beta(base_fn, vxs)?;
        cp.trans_chain(&[u, s1, s2])
    })?;

    let list_drop_suc_cons = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let ll = cp.arena_mut().ty_fun(l0, l0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vxs = cp.arena_mut().mk_fvar(1, l0);
        let ve = cp.arena_mut().mk_fvar(2, tv0);
        let vt = cp.arena_mut().mk_fvar(3, l0);
        let vk = cp.arena_mut().mk_fvar(4, nat);
        let vrec = cp.arena_mut().mk_fvar(5, ll);
        let vys = cp.arena_mut().mk_fvar(6, l0);
        let base_fn = mk_lam(cp.arena_mut(), 6, l0, vys);
        let tail_y = mk_list_tail(cp.arena_mut(), tv0, vys);
        let step_fn = mk_lam_many(
            cp.arena_mut(),
            &[(4, nat), (5, ll), (6, l0)],
            cp.arena_mut().mk_app(vrec, tail_y),
        );
        let unf_s = {
            let lhs = mk_list_drop(cp.arena_mut(), tv0, vn, vxs);
            let rec_n = mk_nat_rec(cp.arena_mut(), ll, base_fn, step_fn, vn);
            let rhs = cp.arena_mut().mk_app(rec_n, vxs);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let sn = mk_nat_suc(cp.arena_mut(), vn);
        let cet = mk_cons(cp.arena_mut(), tv0, ve, vt);
        let u1 = cp.use_lemma(list_drop_unfold, unf_s, vec![], vec![(0, nat, sn), (1, l0, cet)])?;
        let rs = cp.nat_rec_suc(na, ll, base_fn, step_fn, vn)?;
        let r_cet = cp.refl(cet)?;
        let s1 = cp.mk_comb(rs, r_cet)?;
        let rec_n = mk_nat_rec(cp.arena_mut(), ll, base_fn, step_fn, vn);
        let br = cp.beta_reduce_n(step_fn, &[vn, rec_n, cet])?;
        let tc_s = {
            let ze = cp.arena_mut().mk_fvar(1, tv0);
            let zt = cp.arena_mut().mk_fvar(2, l0);
            let lhs = mk_list_tail(cp.arena_mut(), tv0, mk_cons(cp.arena_mut(), tv0, ze, zt));
            cp.arena_mut().mk_eq_typed(l0, lhs, zt)
        };
        let tc = cp.use_lemma(list_tail_cons, tc_s, vec![], vec![(1, tv0, ve), (2, l0, vt)])?;
        let s2 = cp.app_eq(rec_n, tc)?;
        let u_t = cp.use_lemma(list_drop_unfold, unf_s, vec![], vec![(1, l0, vt)])?;
        let u_t_s = cp.sym(u_t)?;
        cp.trans_chain(&[u1, s1, br, s2, u_t_s])
    })?;

    let list_drop_append_len = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let vxs = cp.arena_mut().mk_fvar(0, l0);
        let vys = cp.arena_mut().mk_fvar(1, l0);
        let vh = cp.arena_mut().mk_fvar(2, tv0);
        let vt = cp.arena_mut().mk_fvar(3, l0);
        let pbody = {
            let len_x = mk_list_len(cp.arena_mut(), tv0, vxs);
            let app = mk_append(cp.arena_mut(), tv0, vxs, vys);
            let lhs = mk_list_drop(cp.arena_mut(), tv0, len_x, app);
            cp.arena_mut().mk_eq_typed(l0, lhs, vys)
        };
        let pred = mk_lam(cp.arena_mut(), 0, l0, pbody);
        let drop_c = cp.arena_mut().mk_const(C_LIST_DROP, vec![tv0]);

        let base = {
            let ln = cp_list_len_nil(cp, na, tv0)?;
            let an = cp_append_nil(cp, nl, tv0, vys)?;
            let s1 = cp.app2_eq(drop_c, ln, an)?;
            let dz_s = {
                let zxs = cp.arena_mut().mk_fvar(1, l0);
                let nz = mk_nat_zero(cp.arena_mut());
                let lhs = mk_list_drop(cp.arena_mut(), tv0, nz, zxs);
                cp.arena_mut().mk_eq_typed(l0, lhs, zxs)
            };
            let dz = cp.use_lemma(list_drop_zero, dz_s, vec![], vec![(1, l0, vys)])?;
            cp.trans(s1, dz)?
        };
        let step = {
            let len_t = mk_list_len(cp.arena_mut(), tv0, vt);
            let app_t = mk_append(cp.arena_mut(), tv0, vt, vys);
            let ih_tm = cp.arena_mut().mk_eq_typed(l0, mk_list_drop(cp.arena_mut(), tv0, len_t, app_t), vys);
            let ih = cp.assume(ih_tm);
            let lc = cp_list_len_cons(cp, na, tv0, vh, vt)?;
            let ac = cp_append_cons(cp, nl, tv0, vh, vt, vys)?;
            let s1 = cp.app2_eq(drop_c, lc, ac)?;
            let dsc_s = {
                let zn = cp.arena_mut().mk_fvar(0, nat);
                let ze = cp.arena_mut().mk_fvar(2, tv0);
                let zt = cp.arena_mut().mk_fvar(3, l0);
                let sn = mk_nat_suc(cp.arena_mut(), zn);
                let cet = mk_cons(cp.arena_mut(), tv0, ze, zt);
                let lhs = mk_list_drop(cp.arena_mut(), tv0, sn, cet);
                let rhs = mk_list_drop(cp.arena_mut(), tv0, zn, zt);
                cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
            };
            let s2 = cp.use_lemma(
                list_drop_suc_cons,
                dsc_s,
                vec![],
                vec![(0, nat, len_t), (2, tv0, vh), (3, l0, app_t)],
            )?;
            let eq = cp.trans_chain(&[s1, s2, ih])?;
            let imp = cp.disch(l, ih_tm, eq)?;
            cp.forall_intro_many(l, &[(2, tv0), (3, l0)], imp)?
        };
        let all = cp.list_ind(nl, tv0, pred, base, step)?;
        cp.forall_elim(l, all, vxs)
    })?;

    // APPEND associativity, APPEND xs [] = xs, LIST_LEN (APPEND xs ys) = LIST_LEN xs + LIST_LEN ys
    let list_append_assoc = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let vxs = cp.arena_mut().mk_fvar(0, l0);
        let vys = cp.arena_mut().mk_fvar(1, l0);
        let vzs = cp.arena_mut().mk_fvar(2, l0);
        let vh = cp.arena_mut().mk_fvar(3, tv0);
        let vt = cp.arena_mut().mk_fvar(4, l0);
        let pbody = {
            let xy = mk_append(cp.arena_mut(), tv0, vxs, vys);
            let lhs = mk_append(cp.arena_mut(), tv0, xy, vzs);
            let yz = mk_append(cp.arena_mut(), tv0, vys, vzs);
            let rhs = mk_append(cp.arena_mut(), tv0, vxs, yz);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let pred = mk_lam(cp.arena_mut(), 0, l0, pbody);
        let app_c = cp.arena_mut().mk_const(C_APPEND, vec![tv0]);
        let yz = mk_append(cp.arena_mut(), tv0, vys, vzs);
        let base = {
            let a1 = cp_append_nil(cp, nl, tv0, vys)?;
            let rz = cp.refl(vzs)?;
            let s1 = cp.app2_eq(app_c, a1, rz)?;
            let a2 = cp_append_nil(cp, nl, tv0, yz)?;
            let a2_s = cp.sym(a2)?;
            cp.trans(s1, a2_s)?
        };
        let step = {
            let ty = mk_append(cp.arena_mut(), tv0, vt, vys);
            let ih_tm = cp.arena_mut().mk_eq_typed(
                l0,
                mk_append(cp.arena_mut(), tv0, ty, vzs),
                mk_append(cp.arena_mut(), tv0, vt, yz),
            );
            let ih = cp.assume(ih_tm);
            let ac1 = cp_append_cons(cp, nl, tv0, vh, vt, vys)?;
            let rz = cp.refl(vzs)?;
            let s1 = cp.app2_eq(app_c, ac1, rz)?;
            let s2 = cp_append_cons(cp, nl, tv0, vh, ty, vzs)?;
            let cons_h = {
                let cc = cp.arena_mut().mk_const(C_CONS, vec![tv0]);
                cp.arena_mut().mk_app(cc, vh)
            };
            let s3 = cp.app_eq(cons_h, ih)?;
            let ac2 = cp_append_cons(cp, nl, tv0, vh, vt, yz)?;
            let ac2_s = cp.sym(ac2)?;
            let eq = cp.trans_chain(&[s1, s2, s3, ac2_s])?;
            let imp = cp.disch(l, ih_tm, eq)?;
            cp.forall_intro_many(l, &[(3, tv0), (4, l0)], imp)?
        };
        let all = cp.list_ind(nl, tv0, pred, base, step)?;
        cp.forall_elim(l, all, vxs)
    })?;

    let list_append_nil_r = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let vxs = cp.arena_mut().mk_fvar(0, l0);
        let vh = cp.arena_mut().mk_fvar(1, tv0);
        let vt = cp.arena_mut().mk_fvar(2, l0);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let pbody = {
            let lhs = mk_append(cp.arena_mut(), tv0, vxs, nil0);
            cp.arena_mut().mk_eq_typed(l0, lhs, vxs)
        };
        let pred = mk_lam(cp.arena_mut(), 0, l0, pbody);
        let base = cp_append_nil(cp, nl, tv0, nil0)?;
        let step = {
            let ih_tm = cp.arena_mut().mk_eq_typed(l0, mk_append(cp.arena_mut(), tv0, vt, nil0), vt);
            let ih = cp.assume(ih_tm);
            let ac = cp_append_cons(cp, nl, tv0, vh, vt, nil0)?;
            let cons_h = {
                let cc = cp.arena_mut().mk_const(C_CONS, vec![tv0]);
                cp.arena_mut().mk_app(cc, vh)
            };
            let s2 = cp.app_eq(cons_h, ih)?;
            let eq = cp.trans(ac, s2)?;
            let imp = cp.disch(l, ih_tm, eq)?;
            cp.forall_intro_many(l, &[(1, tv0), (2, l0)], imp)?
        };
        let all = cp.list_ind(nl, tv0, pred, base, step)?;
        cp.forall_elim(l, all, vxs)
    })?;

    let list_len_append = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let vxs = cp.arena_mut().mk_fvar(0, l0);
        let vys = cp.arena_mut().mk_fvar(1, l0);
        let vh = cp.arena_mut().mk_fvar(2, tv0);
        let vt = cp.arena_mut().mk_fvar(3, l0);
        let pbody = {
            let lhs = mk_list_len(cp.arena_mut(), tv0, mk_append(cp.arena_mut(), tv0, vxs, vys));
            let lx = mk_list_len(cp.arena_mut(), tv0, vxs);
            let ly = mk_list_len(cp.arena_mut(), tv0, vys);
            let rhs = mk_nat_add(cp.arena_mut(), lx, ly);
            cp.arena_mut().mk_eq_typed(nat, lhs, rhs)
        };
        let pred = mk_lam(cp.arena_mut(), 0, l0, pbody);
        let len_c = cp.arena_mut().mk_const(C_LIST_LEN, vec![tv0]);
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let ly = mk_list_len(cp.arena_mut(), tv0, vys);
        let base = {
            let an = cp_append_nil(cp, nl, tv0, vys)?;
            let s1 = cp.app_eq(len_c, an)?;
            let az = cp.nat_add_zero_l(na, ly);
            let az_s = cp.sym(az)?;
            let ln = cp_list_len_nil(cp, na, tv0)?;
            let ln_s = cp.sym(ln)?;
            let r_ly = cp.refl(ly)?;
            let s2 = cp.app2_eq(add_c, ln_s, r_ly)?;
            cp.trans_chain(&[s1, az_s, s2])?
        };
        let step = {
            let lt = mk_list_len(cp.arena_mut(), tv0, vt);
            let app_t = mk_append(cp.arena_mut(), tv0, vt, vys);
            let ih_tm = cp.arena_mut().mk_eq_typed(
                nat,
                mk_list_len(cp.arena_mut(), tv0, app_t),
                mk_nat_add(cp.arena_mut(), lt, ly),
            );
            let ih = cp.assume(ih_tm);
            let ac = cp_append_cons(cp, nl, tv0, vh, vt, vys)?;
            let s1 = cp.app_eq(len_c, ac)?;
            let s2 = cp_list_len_cons(cp, na, tv0, vh, app_t)?;
            let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
            let s3 = cp.app_eq(suc_c, ih)?;
            let asl = cp.nat_add_suc_l(na, lt, ly);
            let asl_s = cp.sym(asl)?;
            let lc = cp_list_len_cons(cp, na, tv0, vh, vt)?;
            let lc_s = cp.sym(lc)?;
            let r_ly = cp.refl(ly)?;
            let s4 = cp.app2_eq(add_c, lc_s, r_ly)?;
            let eq = cp.trans_chain(&[s1, s2, s3, asl_s, s4])?;
            let imp = cp.disch(l, ih_tm, eq)?;
            cp.forall_intro_many(l, &[(2, tv0), (3, l0)], imp)?
        };
        let all = cp.list_ind(nl, tv0, pred, base, step)?;
        cp.forall_elim(l, all, vxs)
    })?;

    // 6. LIST_NTH_OR def idx xs := LIST_HEAD_OR def (LIST_DROP idx xs)
    let list_nth_or_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let l0 = ty_list(a, tv0);
        let vd = a.mk_fvar(0, tv0);
        let vi = a.mk_fvar(1, nat);
        let vxs = a.mk_fvar(2, l0);
        let dr = mk_list_drop(a, tv0, vi, vxs);
        let body = mk_list_head_or(a, tv0, vd, dr);
        Ok(mk_lam_many(a, &[(0, tv0), (1, nat), (2, l0)], body))
    };
    let list_nth_or_def = admit_def_const_safe(
        core,
        C_LIST_NTH_OR,
        1,
        register_posix_disk_sigs,
        list_nth_or_rhs,
    )?;
    let list_nth_or_unfold = admit_unfold_safe(
        core,
        C_LIST_NTH_OR,
        1,
        list_nth_or_def,
        |a| {
            let tv0 = a.ty_var(0);
            vec![tv0, ty_nat(a), ty_list(a, tv0)]
        },
        register_posix_disk_sigs,
        list_nth_or_rhs,
    )?;

    let list_nth_or_zero_cons = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let vd = cp.arena_mut().mk_fvar(0, tv0);
        let vi = cp.arena_mut().mk_fvar(1, nat);
        let vxs = cp.arena_mut().mk_fvar(2, l0);
        let ve = cp.arena_mut().mk_fvar(3, tv0);
        let vt = cp.arena_mut().mk_fvar(4, l0);
        let nz = mk_nat_zero(cp.arena_mut());
        let cet = mk_cons(cp.arena_mut(), tv0, ve, vt);
        let unf_s = {
            let lhs = mk_list_nth_or(cp.arena_mut(), tv0, vd, vi, vxs);
            let rhs = mk_list_head_or(cp.arena_mut(), tv0, vd, mk_list_drop(cp.arena_mut(), tv0, vi, vxs));
            cp.arena_mut().mk_eq_typed(tv0, lhs, rhs)
        };
        let u = cp.use_lemma(list_nth_or_unfold, unf_s, vec![], vec![(1, nat, nz), (2, l0, cet)])?;
        let dz_s = {
            let zxs = cp.arena_mut().mk_fvar(1, l0);
            let lhs = mk_list_drop(cp.arena_mut(), tv0, nz, zxs);
            cp.arena_mut().mk_eq_typed(l0, lhs, zxs)
        };
        let dz = cp.use_lemma(list_drop_zero, dz_s, vec![], vec![(1, l0, cet)])?;
        let ho_d = {
            let c = cp.arena_mut().mk_const(C_LIST_HEAD_OR, vec![tv0]);
            cp.arena_mut().mk_app(c, vd)
        };
        let s1 = cp.app_eq(ho_d, dz)?;
        let hoc_s = {
            let zd = cp.arena_mut().mk_fvar(0, tv0);
            let ze = cp.arena_mut().mk_fvar(2, tv0);
            let zt = cp.arena_mut().mk_fvar(3, l0);
            let lhs = mk_list_head_or(cp.arena_mut(), tv0, zd, mk_cons(cp.arena_mut(), tv0, ze, zt));
            cp.arena_mut().mk_eq_typed(tv0, lhs, ze)
        };
        let s2 = cp.use_lemma(
            list_head_or_cons,
            hoc_s,
            vec![],
            vec![(0, tv0, vd), (2, tv0, ve), (3, l0, vt)],
        )?;
        cp.trans_chain(&[u, s1, s2])
    })?;

    let list_nth_or_suc_cons = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let vd = cp.arena_mut().mk_fvar(0, tv0);
        let vi = cp.arena_mut().mk_fvar(1, nat);
        let vxs = cp.arena_mut().mk_fvar(2, l0);
        let ve = cp.arena_mut().mk_fvar(3, tv0);
        let vt = cp.arena_mut().mk_fvar(4, l0);
        let si = mk_nat_suc(cp.arena_mut(), vi);
        let cet = mk_cons(cp.arena_mut(), tv0, ve, vt);
        let unf_s = {
            let lhs = mk_list_nth_or(cp.arena_mut(), tv0, vd, vi, vxs);
            let rhs = mk_list_head_or(cp.arena_mut(), tv0, vd, mk_list_drop(cp.arena_mut(), tv0, vi, vxs));
            cp.arena_mut().mk_eq_typed(tv0, lhs, rhs)
        };
        let u = cp.use_lemma(list_nth_or_unfold, unf_s, vec![], vec![(1, nat, si), (2, l0, cet)])?;
        let dsc_s = {
            let zn = cp.arena_mut().mk_fvar(0, nat);
            let ze = cp.arena_mut().mk_fvar(2, tv0);
            let zt = cp.arena_mut().mk_fvar(3, l0);
            let sn = mk_nat_suc(cp.arena_mut(), zn);
            let lhs = mk_list_drop(cp.arena_mut(), tv0, sn, mk_cons(cp.arena_mut(), tv0, ze, zt));
            let rhs = mk_list_drop(cp.arena_mut(), tv0, zn, zt);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let dsc = cp.use_lemma(
            list_drop_suc_cons,
            dsc_s,
            vec![],
            vec![(0, nat, vi), (2, tv0, ve), (3, l0, vt)],
        )?;
        let ho_d = {
            let c = cp.arena_mut().mk_const(C_LIST_HEAD_OR, vec![tv0]);
            cp.arena_mut().mk_app(c, vd)
        };
        let s1 = cp.app_eq(ho_d, dsc)?;
        let u_t = cp.use_lemma(list_nth_or_unfold, unf_s, vec![], vec![(2, l0, vt)])?;
        let u_t_s = cp.sym(u_t)?;
        cp.trans_chain(&[u, s1, u_t_s])
    })?;

    // 7. LIST_SET_AT def idx val xs
    let list_set_at_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let l0 = ty_list(a, tv0);
        let ll = a.ty_fun(l0, l0);
        let vd = a.mk_fvar(0, tv0);
        let vi = a.mk_fvar(1, nat);
        let vv = a.mk_fvar(2, tv0);
        let vxs = a.mk_fvar(3, l0);
        let vk = a.mk_fvar(4, nat);
        let vrec = a.mk_fvar(5, ll);
        let vys = a.mk_fvar(6, l0);
        let base_fn = mk_lam(a, 6, l0, mk_cons(a, tv0, vv, mk_list_tail(a, tv0, vys)));
        let hd = mk_list_head_or(a, tv0, vd, vys);
        let tl = mk_list_tail(a, tv0, vys);
        let step_fn = mk_lam_many(
            a,
            &[(4, nat), (5, ll), (6, l0)],
            mk_cons(a, tv0, hd, a.mk_app(vrec, tl)),
        );
        let rec_i = mk_nat_rec(a, ll, base_fn, step_fn, vi);
        let body = a.mk_app(rec_i, vxs);
        Ok(mk_lam_many(a, &[(0, tv0), (1, nat), (2, tv0), (3, l0)], body))
    };
    let list_set_at_def = admit_def_const_safe(
        core,
        C_LIST_SET_AT,
        1,
        register_posix_disk_sigs,
        list_set_at_rhs,
    )?;
    let list_set_at_unfold = admit_unfold_safe(
        core,
        C_LIST_SET_AT,
        1,
        list_set_at_def,
        |a| {
            let tv0 = a.ty_var(0);
            vec![tv0, ty_nat(a), tv0, ty_list(a, tv0)]
        },
        register_posix_disk_sigs,
        list_set_at_rhs,
    )?;

    let list_set_at_zero = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let ll = cp.arena_mut().ty_fun(l0, l0);
        let vd = cp.arena_mut().mk_fvar(0, tv0);
        let vi = cp.arena_mut().mk_fvar(1, nat);
        let vv = cp.arena_mut().mk_fvar(2, tv0);
        let vxs = cp.arena_mut().mk_fvar(3, l0);
        let vk = cp.arena_mut().mk_fvar(4, nat);
        let vrec = cp.arena_mut().mk_fvar(5, ll);
        let vys = cp.arena_mut().mk_fvar(6, l0);
        let base_fn = mk_lam(
            cp.arena_mut(),
            6,
            l0,
            mk_cons(cp.arena_mut(), tv0, vv, mk_list_tail(cp.arena_mut(), tv0, vys)),
        );
        let hd = mk_list_head_or(cp.arena_mut(), tv0, vd, vys);
        let tl = mk_list_tail(cp.arena_mut(), tv0, vys);
        let step_fn = mk_lam_many(
            cp.arena_mut(),
            &[(4, nat), (5, ll), (6, l0)],
            mk_cons(cp.arena_mut(), tv0, hd, cp.arena_mut().mk_app(vrec, tl)),
        );
        let nz = mk_nat_zero(cp.arena_mut());
        let unf_s = {
            let lhs = mk_list_set_at(cp.arena_mut(), tv0, vd, vi, vv, vxs);
            let rec_i = mk_nat_rec(cp.arena_mut(), ll, base_fn, step_fn, vi);
            let rhs = cp.arena_mut().mk_app(rec_i, vxs);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let u = cp.use_lemma(list_set_at_unfold, unf_s, vec![], vec![(1, nat, nz)])?;
        let rz = cp.nat_rec_zero(na, ll, base_fn, step_fn)?;
        let r_xs = cp.refl(vxs)?;
        let s1 = cp.mk_comb(rz, r_xs)?;
        let s2 = cp.beta(base_fn, vxs)?;
        cp.trans_chain(&[u, s1, s2])
    })?;

    let list_set_at_suc = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let ll = cp.arena_mut().ty_fun(l0, l0);
        let vd = cp.arena_mut().mk_fvar(0, tv0);
        let vi = cp.arena_mut().mk_fvar(1, nat);
        let vv = cp.arena_mut().mk_fvar(2, tv0);
        let vxs = cp.arena_mut().mk_fvar(3, l0);
        let vk = cp.arena_mut().mk_fvar(4, nat);
        let vrec = cp.arena_mut().mk_fvar(5, ll);
        let vys = cp.arena_mut().mk_fvar(6, l0);
        let base_fn = mk_lam(
            cp.arena_mut(),
            6,
            l0,
            mk_cons(cp.arena_mut(), tv0, vv, mk_list_tail(cp.arena_mut(), tv0, vys)),
        );
        let hd = mk_list_head_or(cp.arena_mut(), tv0, vd, vys);
        let tl = mk_list_tail(cp.arena_mut(), tv0, vys);
        let step_fn = mk_lam_many(
            cp.arena_mut(),
            &[(4, nat), (5, ll), (6, l0)],
            mk_cons(cp.arena_mut(), tv0, hd, cp.arena_mut().mk_app(vrec, tl)),
        );
        let si = mk_nat_suc(cp.arena_mut(), vi);
        let unf_s = {
            let lhs = mk_list_set_at(cp.arena_mut(), tv0, vd, vi, vv, vxs);
            let rec_i = mk_nat_rec(cp.arena_mut(), ll, base_fn, step_fn, vi);
            let rhs = cp.arena_mut().mk_app(rec_i, vxs);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let u = cp.use_lemma(list_set_at_unfold, unf_s, vec![], vec![(1, nat, si)])?;
        let rs = cp.nat_rec_suc(na, ll, base_fn, step_fn, vi)?;
        let r_xs = cp.refl(vxs)?;
        let s1 = cp.mk_comb(rs, r_xs)?;
        let rec_i = mk_nat_rec(cp.arena_mut(), ll, base_fn, step_fn, vi);
        let br = cp.beta_reduce_n(step_fn, &[vi, rec_i, vxs])?;
        let tl_xs = mk_list_tail(cp.arena_mut(), tv0, vxs);
        let u_t = cp.use_lemma(list_set_at_unfold, unf_s, vec![], vec![(3, l0, tl_xs)])?;
        let u_t_s = cp.sym(u_t)?;
        let hd_xs = mk_list_head_or(cp.arena_mut(), tv0, vd, vxs);
        let cons_hd = {
            let cc = cp.arena_mut().mk_const(C_CONS, vec![tv0]);
            cp.arena_mut().mk_app(cc, hd_xs)
        };
        let s2 = cp.app_eq(cons_hd, u_t_s)?;
        cp.trans_chain(&[u, s1, br, s2])
    })?;

    let list_nth_set_at_zero = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let vd = cp.arena_mut().mk_fvar(0, tv0);
        let vv = cp.arena_mut().mk_fvar(2, tv0);
        let vxs = cp.arena_mut().mk_fvar(3, l0);
        let nz = mk_nat_zero(cp.arena_mut());
        let sz_s = {
            let lhs = mk_list_set_at(cp.arena_mut(), tv0, vd, nz, vv, vxs);
            let rhs = mk_cons(cp.arena_mut(), tv0, vv, mk_list_tail(cp.arena_mut(), tv0, vxs));
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let sz = cp.ref_thm(list_set_at_zero, sz_s);
        let nth_c = cp.arena_mut().mk_const(crate::godel_switch::C_LIST_NTH, vec![tv0]);
        let r_z = cp.refl(nz)?;
        let s1 = cp.app2_eq(nth_c, sz, r_z)?;
        let tl_xs = mk_list_tail(cp.arena_mut(), tv0, vxs);
        let s2 = cp_list_nth_cons_zero(cp, na, tv0, vv, tl_xs)?;
        cp.trans(s1, s2)
    })?;

    // 8. TABULATE_FROM start len f := NAT_REC (λs. []) (λk rec s. CONS (f s) (rec (Suc s))) len start
    let tabulate_from_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let tv0 = a.ty_var(0);
        let l0 = ty_list(a, tv0);
        let nf = a.ty_fun(nat, tv0);
        let nl_ty = a.ty_fun(nat, l0);
        let vs = a.mk_fvar(0, nat);
        let vn = a.mk_fvar(1, nat);
        let vf = a.mk_fvar(2, nf);
        let vk = a.mk_fvar(3, nat);
        let vrec = a.mk_fvar(4, nl_ty);
        let vs2 = a.mk_fvar(5, nat);
        let nil0 = mk_nil(a, tv0);
        let base_fn = mk_lam(a, 5, nat, nil0);
        let f_s2 = a.mk_app(vf, vs2);
        let rec_ss = a.mk_app(vrec, mk_nat_suc(a, vs2));
        let step_fn = mk_lam_many(a, &[(3, nat), (4, nl_ty), (5, nat)], mk_cons(a, tv0, f_s2, rec_ss));
        let rec_n = mk_nat_rec(a, nl_ty, base_fn, step_fn, vn);
        let body = a.mk_app(rec_n, vs);
        Ok(mk_lam_many(a, &[(0, nat), (1, nat), (2, nf)], body))
    };
    let tabulate_from_def = admit_def_const_safe(
        core,
        C_TABULATE_FROM,
        1,
        register_posix_disk_sigs,
        tabulate_from_rhs,
    )?;
    let tabulate_from_unfold = admit_unfold_safe(
        core,
        C_TABULATE_FROM,
        1,
        tabulate_from_def,
        |a| {
            let nat = ty_nat(a);
            let tv0 = a.ty_var(0);
            vec![nat, nat, a.ty_fun(nat, tv0)]
        },
        register_posix_disk_sigs,
        tabulate_from_rhs,
    )?;

    let tabulate_from_zero = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let nf = cp.arena_mut().ty_fun(nat, tv0);
        let nl_ty = cp.arena_mut().ty_fun(nat, l0);
        let vs = cp.arena_mut().mk_fvar(0, nat);
        let vn = cp.arena_mut().mk_fvar(1, nat);
        let vf = cp.arena_mut().mk_fvar(2, nf);
        let vk = cp.arena_mut().mk_fvar(3, nat);
        let vrec = cp.arena_mut().mk_fvar(4, nl_ty);
        let vs2 = cp.arena_mut().mk_fvar(5, nat);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let base_fn = mk_lam(cp.arena_mut(), 5, nat, nil0);
        let f_s2 = cp.arena_mut().mk_app(vf, vs2);
        let rec_ss = cp.arena_mut().mk_app(vrec, mk_nat_suc(cp.arena_mut(), vs2));
        let step_fn = mk_lam_many(
            cp.arena_mut(),
            &[(3, nat), (4, nl_ty), (5, nat)],
            mk_cons(cp.arena_mut(), tv0, f_s2, rec_ss),
        );
        let nz = mk_nat_zero(cp.arena_mut());
        let unf_s = {
            let lhs = mk_tabulate_from(cp.arena_mut(), tv0, vs, vn, vf);
            let rec_n = mk_nat_rec(cp.arena_mut(), nl_ty, base_fn, step_fn, vn);
            let rhs = cp.arena_mut().mk_app(rec_n, vs);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let u = cp.use_lemma(tabulate_from_unfold, unf_s, vec![], vec![(1, nat, nz)])?;
        let rz = cp.nat_rec_zero(na, nl_ty, base_fn, step_fn)?;
        let r_s = cp.refl(vs)?;
        let s1 = cp.mk_comb(rz, r_s)?;
        let s2 = cp.beta(base_fn, vs)?;
        cp.trans_chain(&[u, s1, s2])
    })?;

    let tabulate_from_suc = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let nf = cp.arena_mut().ty_fun(nat, tv0);
        let nl_ty = cp.arena_mut().ty_fun(nat, l0);
        let vs = cp.arena_mut().mk_fvar(0, nat);
        let vn = cp.arena_mut().mk_fvar(1, nat);
        let vf = cp.arena_mut().mk_fvar(2, nf);
        let vk = cp.arena_mut().mk_fvar(3, nat);
        let vrec = cp.arena_mut().mk_fvar(4, nl_ty);
        let vs2 = cp.arena_mut().mk_fvar(5, nat);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let base_fn = mk_lam(cp.arena_mut(), 5, nat, nil0);
        let f_s2 = cp.arena_mut().mk_app(vf, vs2);
        let rec_ss = cp.arena_mut().mk_app(vrec, mk_nat_suc(cp.arena_mut(), vs2));
        let step_fn = mk_lam_many(
            cp.arena_mut(),
            &[(3, nat), (4, nl_ty), (5, nat)],
            mk_cons(cp.arena_mut(), tv0, f_s2, rec_ss),
        );
        let sn = mk_nat_suc(cp.arena_mut(), vn);
        let ss = mk_nat_suc(cp.arena_mut(), vs);
        let unf_s = {
            let lhs = mk_tabulate_from(cp.arena_mut(), tv0, vs, vn, vf);
            let rec_n = mk_nat_rec(cp.arena_mut(), nl_ty, base_fn, step_fn, vn);
            let rhs = cp.arena_mut().mk_app(rec_n, vs);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let u1 = cp.use_lemma(tabulate_from_unfold, unf_s, vec![], vec![(1, nat, sn)])?;
        let rs = cp.nat_rec_suc(na, nl_ty, base_fn, step_fn, vn)?;
        let r_s = cp.refl(vs)?;
        let s1 = cp.mk_comb(rs, r_s)?;
        let rec_n = mk_nat_rec(cp.arena_mut(), nl_ty, base_fn, step_fn, vn);
        let br = cp.beta_reduce_n(step_fn, &[vn, rec_n, vs])?;
        let u_ss = cp.use_lemma(tabulate_from_unfold, unf_s, vec![], vec![(0, nat, ss)])?;
        let u_ss_s = cp.sym(u_ss)?;
        let f_s = cp.arena_mut().mk_app(vf, vs);
        let cons_fs = {
            let cc = cp.arena_mut().mk_const(C_CONS, vec![tv0]);
            cp.arena_mut().mk_app(cc, f_s)
        };
        let s2 = cp.app_eq(cons_fs, u_ss_s)?;
        cp.trans_chain(&[u1, s1, br, s2])
    })?;

    // LIST_LEN (TABULATE_FROM s n f) = n
    let tabulate_from_len = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let nf = cp.arena_mut().ty_fun(nat, tv0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vs = cp.arena_mut().mk_fvar(1, nat);
        let vf = cp.arena_mut().mk_fvar(2, nf);
        let vk = cp.arena_mut().mk_fvar(3, nat);
        let pbody = {
            let lhs = mk_list_len(cp.arena_mut(), tv0, mk_tabulate_from(cp.arena_mut(), tv0, vs, vn, vf));
            let eq = cp.arena_mut().mk_eq_typed(nat, lhs, vn);
            mk_c_forall(cp.arena_mut(), 1, nat, eq)
        };
        let pred = mk_lam(cp.arena_mut(), 0, nat, pbody);
        let len_c = cp.arena_mut().mk_const(C_LIST_LEN, vec![tv0]);
        let tz_s = {
            let zs = cp.arena_mut().mk_fvar(0, nat);
            let zf = cp.arena_mut().mk_fvar(2, nf);
            let nz = mk_nat_zero(cp.arena_mut());
            let lhs = mk_tabulate_from(cp.arena_mut(), tv0, zs, nz, zf);
            let rhs = mk_nil(cp.arena_mut(), tv0);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let ts_s = {
            let zs = cp.arena_mut().mk_fvar(0, nat);
            let zn = cp.arena_mut().mk_fvar(1, nat);
            let zf = cp.arena_mut().mk_fvar(2, nf);
            let lhs = mk_tabulate_from(cp.arena_mut(), tv0, zs, mk_nat_suc(cp.arena_mut(), zn), zf);
            let rhs = mk_cons(
                cp.arena_mut(),
                tv0,
                cp.arena_mut().mk_app(zf, zs),
                mk_tabulate_from(cp.arena_mut(), tv0, mk_nat_suc(cp.arena_mut(), zs), zn, zf),
            );
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let base = {
            let tz = cp.use_lemma(tabulate_from_zero, tz_s, vec![], vec![(0, nat, vs), (2, nf, vf)])?;
            let s1 = cp.app_eq(len_c, tz)?;
            let s2 = cp_list_len_nil(cp, na, tv0)?;
            let eq = cp.trans(s1, s2)?;
            cp.forall_intro(l, 1, nat, eq)?
        };
        let step = {
            let ih_tm = {
                let lhs = mk_list_len(cp.arena_mut(), tv0, mk_tabulate_from(cp.arena_mut(), tv0, vs, vk, vf));
                let eq = cp.arena_mut().mk_eq_typed(nat, lhs, vk);
                mk_c_forall(cp.arena_mut(), 1, nat, eq)
            };
            let ih = cp.assume(ih_tm);
            let ss = mk_nat_suc(cp.arena_mut(), vs);
            let ih_ss = cp.forall_elim(l, ih, ss)?;
            let ts = cp.use_lemma(
                tabulate_from_suc,
                ts_s,
                vec![],
                vec![(0, nat, vs), (1, nat, vk), (2, nf, vf)],
            )?;
            let s1 = cp.app_eq(len_c, ts)?;
            let f_s = cp.arena_mut().mk_app(vf, vs);
            let tab_ss = mk_tabulate_from(cp.arena_mut(), tv0, ss, vk, vf);
            let s2 = cp_list_len_cons(cp, na, tv0, f_s, tab_ss)?;
            let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
            let s3 = cp.app_eq(suc_c, ih_ss)?;
            let eq = cp.trans_chain(&[s1, s2, s3])?;
            let body = cp.forall_intro(l, 1, nat, eq)?;
            let imp = cp.disch(l, ih_tm, body)?;
            cp.forall_intro(l, 3, nat, imp)?
        };
        let all = cp.nat_ind(nl, pred, base, step)?;
        let e1 = cp.forall_elim(l, all, vn)?;
        cp.forall_elim(l, e1, vs)
    })?;

    // TABULATE_FROM extensionality: (∀i. i < n ==> f (s + i) = g (s + i)) ==> TABULATE_FROM s n f = TABULATE_FROM s n g
    let tabulate_from_ext = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let nf = cp.arena_mut().ty_fun(nat, tv0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vs = cp.arena_mut().mk_fvar(1, nat);
        let vf = cp.arena_mut().mk_fvar(2, nf);
        let vg = cp.arena_mut().mk_fvar(3, nf);
        let vi = cp.arena_mut().mk_fvar(4, nat);
        let vk = cp.arena_mut().mk_fvar(5, nat);

        let mk_hyp = |a: &mut HolArena, s_tm: TermId, n_tm: TermId| -> TermId {
            let si = mk_nat_add(a, s_tm, vi);
            let lt = mk_nat_lt(a, vi, n_tm);
            let eq = a.mk_eq_typed(tv0, a.mk_app(vf, si), a.mk_app(vg, si));
            let imp = mk_c_imp(a, lt, eq);
            mk_c_forall(a, 4, nat, imp)
        };
        let pbody = {
            let hyp = mk_hyp(cp.arena_mut(), vs, vn);
            let lhs = mk_tabulate_from(cp.arena_mut(), tv0, vs, vn, vf);
            let rhs = mk_tabulate_from(cp.arena_mut(), tv0, vs, vn, vg);
            let eq = cp.arena_mut().mk_eq_typed(l0, lhs, rhs);
            let imp = mk_c_imp(cp.arena_mut(), hyp, eq);
            mk_c_forall(cp.arena_mut(), 1, nat, imp)
        };
        let pred = mk_lam(cp.arena_mut(), 0, nat, pbody);

        let tz_s = {
            let zs = cp.arena_mut().mk_fvar(0, nat);
            let zf = cp.arena_mut().mk_fvar(2, nf);
            let nz = mk_nat_zero(cp.arena_mut());
            let lhs = mk_tabulate_from(cp.arena_mut(), tv0, zs, nz, zf);
            let rhs = mk_nil(cp.arena_mut(), tv0);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let ts_s = {
            let zs = cp.arena_mut().mk_fvar(0, nat);
            let zn = cp.arena_mut().mk_fvar(1, nat);
            let zf = cp.arena_mut().mk_fvar(2, nf);
            let lhs = mk_tabulate_from(cp.arena_mut(), tv0, zs, mk_nat_suc(cp.arena_mut(), zn), zf);
            let rhs = mk_cons(
                cp.arena_mut(),
                tv0,
                cp.arena_mut().mk_app(zf, zs),
                mk_tabulate_from(cp.arena_mut(), tv0, mk_nat_suc(cp.arena_mut(), zs), zn, zf),
            );
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };

        let base = {
            let nz = mk_nat_zero(cp.arena_mut());
            let hyp = mk_hyp(cp.arena_mut(), vs, nz);
            let tzf = cp.use_lemma(tabulate_from_zero, tz_s, vec![], vec![(0, nat, vs), (2, nf, vf)])?;
            let tzg = cp.use_lemma(tabulate_from_zero, tz_s, vec![], vec![(0, nat, vs), (2, nf, vg)])?;
            let tzg_s = cp.sym(tzg)?;
            let eq = cp.trans(tzf, tzg_s)?;
            let imp = cp.disch(l, hyp, eq)?;
            cp.forall_intro(l, 1, nat, imp)?
        };
        let step = {
            let sk = mk_nat_suc(cp.arena_mut(), vk);
            let ss = mk_nat_suc(cp.arena_mut(), vs);
            let ih_tm = {
                let hyp = mk_hyp(cp.arena_mut(), vs, vk);
                let lhs = mk_tabulate_from(cp.arena_mut(), tv0, vs, vk, vf);
                let rhs = mk_tabulate_from(cp.arena_mut(), tv0, vs, vk, vg);
                let eq = cp.arena_mut().mk_eq_typed(l0, lhs, rhs);
                let imp = mk_c_imp(cp.arena_mut(), hyp, eq);
                mk_c_forall(cp.arena_mut(), 1, nat, imp)
            };
            let ih = cp.assume(ih_tm);
            let hyp_sk = mk_hyp(cp.arena_mut(), vs, sk);
            let h_sk = cp.assume(hyp_sk);

            // Head: f vs = g vs using i = 0 < Suc vk
            let nz = mk_nat_zero(cp.arena_mut());
            let h0 = cp.forall_elim(l, h_sk, nz)?;
            let z_lt_sk = cp.nat_zero_lt_suc(pc, vk);
            let f_sz_eq_g_sz = cp.mp(l, h0, z_lt_sk)?;
            let az_r = cp.nat_add_zero_r(na, vs);
            let f_s_eq_f_sz = cp.sym(cp.app_eq(vf, az_r)?)?;
            let g_sz_eq_g_s = cp.app_eq(vg, az_r)?;
            let head_eq = cp.trans_chain(&[f_s_eq_f_sz, f_sz_eq_g_sz, g_sz_eq_g_s])?;

            // Tail hyp: ∀i. i < vk ==> f (Suc vs + i) = g (Suc vs + i)
            let hyp_tail = {
                let lt_ik = mk_nat_lt(cp.arena_mut(), vi, vk);
                let h_lt = cp.assume(lt_ik);
                // Show Suc vi < Suc vk via nat_lt_unfold / nat_add_le_add_r
                // Note: i < k means Suc i <= k, so Suc (Suc i) <= Suc k, i.e., Suc i < Suc k!
                let si = mk_nat_suc(cp.arena_mut(), vi);
                let u_lt1 = cp.nat_lt_unfold(na, vi, vk);
                let le_si_k = cp.eq_mp(u_lt1, h_lt)?; // Suc i <= k
                // Add 1 on right: Suc i + 1 <= k + 1, or simpler: Suc i <= k ==> Suc (Suc i) <= Suc k
                // From le_si_k: ∃d. Suc i + d = k -> Suc (Suc i) + d = Suc (Suc i + d) = Suc k
                let vd = cp.arena_mut().mk_fvar(6, nat);
                let u_le1 = cp.nat_le_unfold(na, si, vk);
                let ex_d = cp.eq_mp(u_le1, le_si_k)?;
                let sum_eq_tm = cp.arena_mut().mk_eq_typed(nat, mk_nat_add(cp.arena_mut(), si, vd), vk);
                let ssi = mk_nat_suc(cp.arena_mut(), si);
                let le_ssi_sk = {
                    let hd = cp.assume(sum_eq_tm);
                    let asl = cp.nat_add_suc_l(na, si, vd);
                    let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
                    let s_hd = cp.app_eq(suc_c, hd)?;
                    let sum2 = cp.trans(asl, s_hd)?;
                    let le2 = cp.nat_le_from_add(na, ssi, vd, sk, sum2)?;
                    cp.exists_elim(l, ex_d, 6, nat, le2)?
                };
                let u_lt2 = cp.nat_lt_unfold(na, si, sk);
                let lt_si_sk = cp.eq_mp_rev(u_lt2, le_ssi_sk)?;

                let h_si = cp.forall_elim(l, h_sk, si)?;
                let f_eq_g_si = cp.mp(l, h_si, lt_si_sk)?; // f (vs + Suc vi) = g (vs + Suc vi)
                // vs + Suc vi = Suc (vs + vi) = Suc vs + vi
                let asr = cp.nat_add_suc_r(na, vs, vi);
                let asl = cp.nat_add_suc_l(na, vs, vi);
                let asl_s = cp.sym(asl)?;
                let sum_eq = cp.trans(asr, asl_s)?; // vs + Suc vi = Suc vs + vi
                let sum_eq_s = cp.sym(sum_eq)?;
                let f_eq = cp.app_eq(vf, sum_eq_s)?;
                let g_eq = cp.app_eq(vg, sum_eq)?;
                let res = cp.trans_chain(&[f_eq, f_eq_g_si, g_eq])?;
                let imp = cp.disch(l, lt_ik, res)?;
                cp.forall_intro(l, 4, nat, imp)?
            };

            let ih_ss = cp.forall_elim(l, ih, ss)?;
            let tail_eq = cp.mp(l, ih_ss, hyp_tail)?;

            let tsf = cp.use_lemma(
                tabulate_from_suc,
                ts_s,
                vec![],
                vec![(0, nat, vs), (1, nat, vk), (2, nf, vf)],
            )?;
            let tsg = cp.use_lemma(
                tabulate_from_suc,
                ts_s,
                vec![],
                vec![(0, nat, vs), (1, nat, vk), (2, nf, vg)],
            )?;
            let tsg_s = cp.sym(tsg)?;
            let cons_c = cp.arena_mut().mk_const(C_CONS, vec![tv0]);
            let mid = cp.app2_eq(cons_c, head_eq, tail_eq)?;
            let eq = cp.trans_chain(&[tsf, mid, tsg_s])?;
            let imp_sk = cp.disch(l, hyp_sk, eq)?;
            let all_s = cp.forall_intro(l, 1, nat, imp_sk)?;
            let imp = cp.disch(l, ih_tm, all_s)?;
            cp.forall_intro(l, 5, nat, imp)?
        };
        let all = cp.nat_ind(nl, pred, base, step)?;
        let e1 = cp.forall_elim(l, all, vn)?;
        cp.forall_elim(l, e1, vs)
    })?;

    // TABULATE_FROM s (n + m) f = APPEND (TABULATE_FROM s n f) (TABULATE_FROM (s + n) m f)
    let tabulate_from_split = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let nf = cp.arena_mut().ty_fun(nat, tv0);
        let vn = cp.arena_mut().mk_fvar(0, nat);
        let vm = cp.arena_mut().mk_fvar(1, nat);
        let vs = cp.arena_mut().mk_fvar(2, nat);
        let vf = cp.arena_mut().mk_fvar(3, nf);
        let vk = cp.arena_mut().mk_fvar(4, nat);

        let pbody = {
            let lhs = mk_tabulate_from(cp.arena_mut(), tv0, vs, mk_nat_add(cp.arena_mut(), vn, vm), vf);
            let t1 = mk_tabulate_from(cp.arena_mut(), tv0, vs, vn, vf);
            let t2 = mk_tabulate_from(cp.arena_mut(), tv0, mk_nat_add(cp.arena_mut(), vs, vn), vm, vf);
            let rhs = mk_append(cp.arena_mut(), tv0, t1, t2);
            let eq = cp.arena_mut().mk_eq_typed(l0, lhs, rhs);
            mk_c_forall(cp.arena_mut(), 2, nat, eq)
        };
        let pred = mk_lam(cp.arena_mut(), 0, nat, pbody);
        let tab_c = cp.arena_mut().mk_const(C_TABULATE_FROM, vec![tv0]);
        let app_c = cp.arena_mut().mk_const(C_APPEND, vec![tv0]);

        let tz_s = {
            let zs = cp.arena_mut().mk_fvar(0, nat);
            let zf = cp.arena_mut().mk_fvar(2, nf);
            let nz = mk_nat_zero(cp.arena_mut());
            let lhs = mk_tabulate_from(cp.arena_mut(), tv0, zs, nz, zf);
            let rhs = mk_nil(cp.arena_mut(), tv0);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let ts_s = {
            let zs = cp.arena_mut().mk_fvar(0, nat);
            let zn = cp.arena_mut().mk_fvar(1, nat);
            let zf = cp.arena_mut().mk_fvar(2, nf);
            let lhs = mk_tabulate_from(cp.arena_mut(), tv0, zs, mk_nat_suc(cp.arena_mut(), zn), zf);
            let rhs = mk_cons(
                cp.arena_mut(),
                tv0,
                cp.arena_mut().mk_app(zf, zs),
                mk_tabulate_from(cp.arena_mut(), tv0, mk_nat_suc(cp.arena_mut(), zs), zn, zf),
            );
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };

        let base = {
            let r_s = cp.refl(vs)?;
            let r_f = cp.refl(vf)?;
            let az_l = cp.nat_add_zero_l(na, vm);
            let s1 = cp.app_many_eq(tab_c, &[r_s, az_l, r_f])?; // tab s (0 + m) f = tab s m f

            let tz = cp.use_lemma(tabulate_from_zero, tz_s, vec![], vec![(0, nat, vs), (2, nf, vf)])?;
            let az_r = cp.nat_add_zero_r(na, vs);
            let r_m = cp.refl(vm)?;
            let t2_eq = cp.app_many_eq(tab_c, &[az_r, r_m, r_f])?;
            let s2 = cp.app2_eq(app_c, tz, t2_eq)?;
            let t_sm = mk_tabulate_from(cp.arena_mut(), tv0, vs, vm, vf);
            let an = cp_append_nil(cp, nl, tv0, t_sm)?;
            let rhs_eq = cp.trans(s2, an)?;
            let rhs_eq_s = cp.sym(rhs_eq)?;
            let eq = cp.trans(s1, rhs_eq_s)?;
            cp.forall_intro(l, 2, nat, eq)?
        };
        let step = {
            let ss = mk_nat_suc(cp.arena_mut(), vs);
            let ih_tm = {
                let lhs = mk_tabulate_from(cp.arena_mut(), tv0, vs, mk_nat_add(cp.arena_mut(), vk, vm), vf);
                let t1 = mk_tabulate_from(cp.arena_mut(), tv0, vs, vk, vf);
                let t2 = mk_tabulate_from(cp.arena_mut(), tv0, mk_nat_add(cp.arena_mut(), vs, vk), vm, vf);
                let rhs = mk_append(cp.arena_mut(), tv0, t1, t2);
                let eq = cp.arena_mut().mk_eq_typed(l0, lhs, rhs);
                mk_c_forall(cp.arena_mut(), 2, nat, eq)
            };
            let ih = cp.assume(ih_tm);
            let ih_ss = cp.forall_elim(l, ih, ss)?;

            let r_s = cp.refl(vs)?;
            let r_f = cp.refl(vf)?;
            let r_m = cp.refl(vm)?;
            let asl = cp.nat_add_suc_l(na, vk, vm);
            let l1 = cp.app_many_eq(tab_c, &[r_s, asl, r_f])?;
            let km = mk_nat_add(cp.arena_mut(), vk, vm);
            let l2 = cp.use_lemma(
                tabulate_from_suc,
                ts_s,
                vec![],
                vec![(0, nat, vs), (1, nat, km), (2, nf, vf)],
            )?;
            let f_s = cp.arena_mut().mk_app(vf, vs);
            let cons_fs = {
                let cc = cp.arena_mut().mk_const(C_CONS, vec![tv0]);
                cp.arena_mut().mk_app(cc, f_s)
            };
            let l3 = cp.app_eq(cons_fs, ih_ss)?;

            // Suc vs + vk = vs + Suc vk
            let asl2 = cp.nat_add_suc_l(na, vs, vk);
            let asr2 = cp.nat_add_suc_r(na, vs, vk);
            let asr2_s = cp.sym(asr2)?;
            let sum_eq = cp.trans(asl2, asr2_s)?;
            let t2_eq = cp.app_many_eq(tab_c, &[sum_eq, r_m, r_f])?;
            let t1_ss = mk_tabulate_from(cp.arena_mut(), tv0, ss, vk, vf);
            let r_t1 = cp.refl(t1_ss)?;
            let l4 = cp.app_eq(cons_fs, cp.app2_eq(app_c, r_t1, t2_eq)?)?;

            let t2_end = mk_tabulate_from(cp.arena_mut(), tv0, mk_nat_add(cp.arena_mut(), vs, mk_nat_suc(cp.arena_mut(), vk)), vm, vf);
            let ac = cp_append_cons(cp, nl, tv0, f_s, t1_ss, t2_end)?;
            let ac_s = cp.sym(ac)?;
            let ts_k = cp.use_lemma(
                tabulate_from_suc,
                ts_s,
                vec![],
                vec![(0, nat, vs), (1, nat, vk), (2, nf, vf)],
            )?;
            let ts_k_s = cp.sym(ts_k)?;
            let r_t2 = cp.refl(t2_end)?;
            let l5 = cp.app2_eq(app_c, ts_k_s, r_t2)?;

            let eq = cp.trans_chain(&[l1, l2, l3, l4, ac_s, l5])?;
            let body = cp.forall_intro(l, 2, nat, eq)?;
            let imp = cp.disch(l, ih_tm, body)?;
            cp.forall_intro(l, 4, nat, imp)?
        };
        let all = cp.nat_ind(nl, pred, base, step)?;
        let e1 = cp.forall_elim(l, all, vn)?;
        cp.forall_elim(l, e1, vs)
    })?;

    // TABULATE_FROM 0 (LIST_LEN xs) (λi. LIST_NTH_OR d i xs) = xs
    let tabulate_list_nth_or = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let tv0 = cp.arena_mut().ty_var(0);
        let l0 = ty_list(cp.arena_mut(), tv0);
        let nf = cp.arena_mut().ty_fun(nat, tv0);
        let vd = cp.arena_mut().mk_fvar(0, tv0);
        let vxs = cp.arena_mut().mk_fvar(1, l0);
        let vh = cp.arena_mut().mk_fvar(2, tv0);
        let vt = cp.arena_mut().mk_fvar(3, l0);
        let vi = cp.arena_mut().mk_fvar(4, nat);
        let nz = mk_nat_zero(cp.arena_mut());

        let mk_fn = |a: &mut HolArena, xs_tm: TermId| -> TermId {
            mk_lam(a, 4, nat, mk_list_nth_or(a, tv0, vd, vi, xs_tm))
        };
        let pbody = {
            let f_xs = mk_fn(cp.arena_mut(), vxs);
            let lhs = mk_tabulate_from(cp.arena_mut(), tv0, nz, mk_list_len(cp.arena_mut(), tv0, vxs), f_xs);
            cp.arena_mut().mk_eq_typed(l0, lhs, vxs)
        };
        let pred = mk_lam(cp.arena_mut(), 1, l0, pbody);
        let tab_c = cp.arena_mut().mk_const(C_TABULATE_FROM, vec![tv0]);
        let tz_s = {
            let zs = cp.arena_mut().mk_fvar(0, nat);
            let zf = cp.arena_mut().mk_fvar(2, nf);
            let lhs = mk_tabulate_from(cp.arena_mut(), tv0, zs, nz, zf);
            let rhs = mk_nil(cp.arena_mut(), tv0);
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };
        let ts_s = {
            let zs = cp.arena_mut().mk_fvar(0, nat);
            let zn = cp.arena_mut().mk_fvar(1, nat);
            let zf = cp.arena_mut().mk_fvar(2, nf);
            let lhs = mk_tabulate_from(cp.arena_mut(), tv0, zs, mk_nat_suc(cp.arena_mut(), zn), zf);
            let rhs = mk_cons(
                cp.arena_mut(),
                tv0,
                cp.arena_mut().mk_app(zf, zs),
                mk_tabulate_from(cp.arena_mut(), tv0, mk_nat_suc(cp.arena_mut(), zs), zn, zf),
            );
            cp.arena_mut().mk_eq_typed(l0, lhs, rhs)
        };

        let base = {
            let nil0 = mk_nil(cp.arena_mut(), tv0);
            let f_nil = mk_fn(cp.arena_mut(), nil0);
            let r_z = cp.refl(nz)?;
            let ln = cp_list_len_nil(cp, na, tv0)?;
            let r_f = cp.refl(f_nil)?;
            let s1 = cp.app_many_eq(tab_c, &[r_z, ln, r_f])?;
            let tz = cp.use_lemma(tabulate_from_zero, tz_s, vec![], vec![(0, nat, nz), (2, nf, f_nil)])?;
            cp.trans(s1, tz)?
        };
        let step = {
            let len_t = mk_list_len(cp.arena_mut(), tv0, vt);
            let f_t = mk_fn(cp.arena_mut(), vt);
            let ih_tm = cp.arena_mut().mk_eq_typed(
                l0,
                mk_tabulate_from(cp.arena_mut(), tv0, nz, len_t, f_t),
                vt,
            );
            let ih = cp.assume(ih_tm);
            let cht = mk_cons(cp.arena_mut(), tv0, vh, vt);
            let f_cht = mk_fn(cp.arena_mut(), cht);
            let r_z = cp.refl(nz)?;
            let lc = cp_list_len_cons(cp, na, tv0, vh, vt)?;
            let r_f = cp.refl(f_cht)?;
            let s1 = cp.app_many_eq(tab_c, &[r_z, lc, r_f])?;
            let s2 = cp.use_lemma(
                tabulate_from_suc,
                ts_s,
                vec![],
                vec![(0, nat, nz), (1, nat, len_t), (2, nf, f_cht)],
            )?;
            // Head: f_cht 0 = vh
            let b_hd = cp.beta(f_cht, nz)?;
            let nz_s = {
                let zd = cp.arena_mut().mk_fvar(0, tv0);
                let ze = cp.arena_mut().mk_fvar(3, tv0);
                let zt = cp.arena_mut().mk_fvar(4, l0);
                let lhs = mk_list_nth_or(cp.arena_mut(), tv0, zd, nz, mk_cons(cp.arena_mut(), tv0, ze, zt));
                cp.arena_mut().mk_eq_typed(tv0, lhs, ze)
            };
            let h_eq = cp.use_lemma(
                list_nth_or_zero_cons,
                nz_s,
                vec![],
                vec![(0, tv0, vd), (3, tv0, vh), (4, l0, vt)],
            )?;
            let head_eq = cp.trans(b_hd, h_eq)?;

            // Tail: TABULATE_FROM (Suc 0) len_t f_cht = TABULATE_FROM 0 len_t f_t
            // Prove via direct nat_ind on `k`: ∀ s. TABULATE_FROM (Suc s) k f_cht = TABULATE_FROM s k f_t!
            let tail_shift = {
                let vk = cp.arena_mut().mk_fvar(5, nat);
                let vs = cp.arena_mut().mk_fvar(6, nat);
                let p_sh = {
                    let lhs = mk_tabulate_from(cp.arena_mut(), tv0, mk_nat_suc(cp.arena_mut(), vs), vk, f_cht);
                    let rhs = mk_tabulate_from(cp.arena_mut(), tv0, vs, vk, f_t);
                    mk_c_forall(cp.arena_mut(), 6, nat, cp.arena_mut().mk_eq_typed(l0, lhs, rhs))
                };
                let pred_sh = mk_lam(cp.arena_mut(), 5, nat, p_sh);
                let b_sh = {
                    let ss = mk_nat_suc(cp.arena_mut(), vs);
                    let t1 = cp.use_lemma(tabulate_from_zero, tz_s, vec![], vec![(0, nat, ss), (2, nf, f_cht)])?;
                    let t2 = cp.use_lemma(tabulate_from_zero, tz_s, vec![], vec![(0, nat, vs), (2, nf, f_t)])?;
                    let t2_s = cp.sym(t2)?;
                    cp.forall_intro(l, 6, nat, cp.trans(t1, t2_s)?)?
                };
                let s_sh = {
                    let vm = cp.arena_mut().mk_fvar(7, nat);
                    let ih2_tm = {
                        let lhs = mk_tabulate_from(cp.arena_mut(), tv0, mk_nat_suc(cp.arena_mut(), vs), vm, f_cht);
                        let rhs = mk_tabulate_from(cp.arena_mut(), tv0, vs, vm, f_t);
                        mk_c_forall(cp.arena_mut(), 6, nat, cp.arena_mut().mk_eq_typed(l0, lhs, rhs))
                    };
                    let ih2 = cp.assume(ih2_tm);
                    let ss = mk_nat_suc(cp.arena_mut(), vs);
                    let ih2_ss = cp.forall_elim(l, ih2, ss)?;
                    let t1 = cp.use_lemma(tabulate_from_suc, ts_s, vec![], vec![(0, nat, ss), (1, nat, vm), (2, nf, f_cht)])?;
                    let t2 = cp.use_lemma(tabulate_from_suc, ts_s, vec![], vec![(0, nat, vs), (1, nat, vm), (2, nf, f_t)])?;
                    let t2_s = cp.sym(t2)?;
                    let b1 = cp.beta(f_cht, ss)?;
                    let ns_s = {
                        let zd = cp.arena_mut().mk_fvar(0, tv0);
                        let zi = cp.arena_mut().mk_fvar(1, nat);
                        let ze = cp.arena_mut().mk_fvar(3, tv0);
                        let zt = cp.arena_mut().mk_fvar(4, l0);
                        let lhs = mk_list_nth_or(cp.arena_mut(), tv0, zd, mk_nat_suc(cp.arena_mut(), zi), mk_cons(cp.arena_mut(), tv0, ze, zt));
                        let rhs = mk_list_nth_or(cp.arena_mut(), tv0, zd, zi, zt);
                        cp.arena_mut().mk_eq_typed(tv0, lhs, rhs)
                    };
                    let nsc = cp.use_lemma(
                        list_nth_or_suc_cons,
                        ns_s,
                        vec![],
                        vec![(0, tv0, vd), (1, nat, vs), (3, tv0, vh), (4, l0, vt)],
                    )?;
                    let b2 = cp.sym(cp.beta(f_t, vs)?)?;
                    let hd_e = cp.trans_chain(&[b1, nsc, b2])?;
                    let cons_c = cp.arena_mut().mk_const(C_CONS, vec![tv0]);
                    let mid = cp.app2_eq(cons_c, hd_e, ih2_ss)?;
                    let eq = cp.trans_chain(&[t1, mid, t2_s])?;
                    let body = cp.forall_intro(l, 6, nat, eq)?;
                    let imp = cp.disch(l, ih2_tm, body)?;
                    cp.forall_intro(l, 7, nat, imp)?
                };
                let all_sh = cp.nat_ind(nl, pred_sh, b_sh, s_sh)?;
                let e1 = cp.forall_elim(l, all_sh, len_t)?;
                cp.forall_elim(l, e1, nz)?
            };
            let tail_eq = cp.trans(tail_shift, ih)?;
            let cons_c = cp.arena_mut().mk_const(C_CONS, vec![tv0]);
            let s3 = cp.app2_eq(cons_c, head_eq, tail_eq)?;
            let eq = cp.trans_chain(&[s1, s2, s3])?;
            let imp = cp.disch(l, ih_tm, eq)?;
            cp.forall_intro_many(l, &[(2, tv0), (3, l0)], imp)?
        };
        let all = cp.list_ind(nl, tv0, pred, base, step)?;
        cp.forall_elim(l, all, vxs)
    })?;

    // 9. SUBSET_REORDER xs ys := ∀w. LIST_MEM w xs ==> LIST_MEM w ys
    let subset_reorder_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let tv0 = a.ty_var(0);
        let l0 = ty_list(a, tv0);
        let vxs = a.mk_fvar(0, l0);
        let vys = a.mk_fvar(1, l0);
        let vw = a.mk_fvar(2, tv0);
        let imp = mk_c_imp(a, mk_list_mem(a, tv0, vw, vxs), mk_list_mem(a, tv0, vw, vys));
        let body = mk_c_forall(a, 2, tv0, imp);
        Ok(mk_lam_many(a, &[(0, l0), (1, l0)], body))
    };
    let subset_reorder_def = admit_def_const_safe(
        core,
        C_SUBSET_REORDER,
        1,
        register_posix_disk_sigs,
        subset_reorder_rhs,
    )?;
    let subset_reorder_unfold = admit_unfold_safe(
        core,
        C_SUBSET_REORDER,
        1,
        subset_reorder_def,
        |a| {
            let l0 = ty_list(a, a.ty_var(0));
            vec![l0, l0]
        },
        register_posix_disk_sigs,
        subset_reorder_rhs,
    )?;

    Ok(ListCombHashes {
        list_mem_def,
        list_mem_unfold,
        list_mem_nil,
        list_mem_cons,
        list_mem_here,
        list_mem_there,
        list_mem_append,
        list_filter_def,
        list_filter_unfold,
        list_filter_nil,
        list_filter_cons,
        list_filter_mem,
        list_head_opt_def,
        list_head_opt_unfold,
        list_head_opt_nil,
        list_head_opt_cons,
        list_head_or_def,
        list_head_or_unfold,
        list_head_or_nil,
        list_head_or_cons,
        list_tail_def,
        list_tail_unfold,
        list_tail_nil,
        list_tail_cons,
        list_replicate_def,
        list_replicate_unfold,
        list_replicate_zero,
        list_replicate_suc,
        list_len_replicate,
        list_take_def,
        list_take_unfold,
        list_take_zero,
        list_take_suc_cons,
        list_take_append_len,
        list_drop_def,
        list_drop_unfold,
        list_drop_zero,
        list_drop_suc_cons,
        list_drop_append_len,
        list_append_assoc,
        list_append_nil_r,
        list_len_append,
        list_nth_or_def,
        list_nth_or_unfold,
        list_nth_or_zero_cons,
        list_nth_or_suc_cons,
        list_set_at_def,
        list_set_at_unfold,
        list_set_at_zero,
        list_set_at_suc,
        list_nth_set_at_zero,
        tabulate_from_def,
        tabulate_from_unfold,
        tabulate_from_zero,
        tabulate_from_suc,
        tabulate_from_len,
        tabulate_from_ext,
        tabulate_from_split,
        tabulate_list_nth_or,
        subset_reorder_def,
        subset_reorder_unfold,
    })
}

struct CoreTypesHashes {
    collision_free_on_def: Hash,
    collision_free_on_unfold: Hash,
    collision_free_on_neq: Hash,
    is_digest128_rep_def: Hash,
    is_digest128_rep_unfold: Hash,
    digest128_bij: TypeBijectionHashes,
    digest128_len: Hash,
    digest128_zero_def: Hash,
    sector512_rec: RecordDefTypeHashes,
    sector512_zero_def: Hash,
    tear_sector512_def: Hash,
    tear_sector512_unfold: Hash,
    sector512_to_bytes_def: Hash,
    sector512_to_bytes_unfold: Hash,
    bytes_to_sector512_def: Hash,
    bytes_to_sector512_unfold: Hash,
    sector512_roundtrip_prefix: Hash,
    sector4k_rec: RecordDefTypeHashes,
    sector4k_zero_def: Hash,
    tear_sector4k_def: Hash,
    tear_sector4k_unfold: Hash,
    corrupt_sector_def: Hash,
    corrupt_sector_unfold: Hash,
    sector4k_to_bytes_def: Hash,
    sector4k_to_bytes_unfold: Hash,
    bytes_to_sector4k_def: Hash,
    bytes_to_sector4k_unfold: Hash,
    sector4k_roundtrip_prefix: Hash,
    fail_event_rec: RecordDefTypeHashes,
    fd_target_rec: RecordDefTypeHashes,
    fd_file_def: Hash,
    fd_file_unfold: Hash,
    fd_dir_def: Hash,
    fd_dir_unfold: Hash,
    fd_case_def: Hash,
    fd_case_unfold: Hash,
    fd_file_neq_dir: Hash,
    posix_disk_rec: RecordDefTypeHashes,
    crash_sched_rec: RecordDefTypeHashes,
    honest_drive_def: Hash,
    honest_drive_unfold: Hash,
    disk_op_tag_enum: EnumDefTypeHashes,
}

fn admit_core_types(
    core: &mut Core,
    bv: &BvTheoryHashes,
    lc: &ListCombHashes,
) -> Result<CoreTypesHashes, CombError> {
    let pc = &bv.pc;
    let na = &pc.na;
    let nl = &na.nl;
    let l = &nl.logic;

    // 1. Digest128: subtype of Bytes (`List Bv8`) with `LIST_LEN bs = 128`
    let is_d128_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let u8_t = ty_bv8(a);
        let bs = ty_bytes(a);
        let vbs = a.mk_fvar(0, bs);
        let len_bs = mk_list_len(a, u8_t, vbs);
        let n128 = mk_nat_numeral(a, 128);
        let eq = a.mk_eq_typed(nat, len_bs, n128);
        Ok(mk_lam(a, 0, bs, eq))
    };
    let is_digest128_rep_def = admit_def_const_safe(
        core,
        C_IS_DIGEST128_REP,
        0,
        register_posix_disk_sigs,
        is_d128_rhs,
    )?;
    let is_digest128_rep_unfold = admit_unfold_safe(
        core,
        C_IS_DIGEST128_REP,
        0,
        is_digest128_rep_def,
        |a| vec![ty_bytes(a)],
        register_posix_disk_sigs,
        is_d128_rhs,
    )?;

    let digest128_bij = admit_subtype_def_type(
        core,
        l,
        TY_DIGEST128,
        0,
        C_ABS_DIGEST128,
        C_REP_DIGEST128,
        register_posix_disk_sigs,
        |a| Ok((a.mk_const0(C_IS_DIGEST128_REP), ty_bytes(a))),
        |cp| {
            let b = cp.arena().ty_bool();
            let nat = ty_nat(cp.arena_mut());
            let u8_t = ty_bv8(cp.arena_mut());
            let bs = ty_bytes(cp.arena_mut());
            let n128 = mk_nat_numeral(cp.arena_mut(), 128);
            let z8 = mk_bv8_zero(cp.arena_mut());
            let wit = mk_list_replicate(cp.arena_mut(), u8_t, n128, z8);
            let len_rep_s = {
                let tv0 = cp.arena_mut().ty_var(0);
                let zn = cp.arena_mut().mk_fvar(0, nat);
                let zx = cp.arena_mut().mk_fvar(1, tv0);
                let lhs = mk_list_len(
                    cp.arena_mut(),
                    tv0,
                    mk_list_replicate(cp.arena_mut(), tv0, zn, zx),
                );
                cp.arena_mut().mk_eq_typed(nat, lhs, zn)
            };
            let len_eq = cp.use_lemma(
                lc.list_len_replicate,
                len_rep_s,
                vec![(0, u8_t)],
                vec![(0, nat, n128), (1, u8_t, z8)],
            )?;
            let is_unf_s = {
                let vbs = cp.arena_mut().mk_fvar(0, bs);
                let lhs = cp.arena_mut().mk_app(cp.arena_mut().mk_const0(C_IS_DIGEST128_REP), vbs);
                let rhs = cp.arena_mut().mk_eq_typed(nat, mk_list_len(cp.arena_mut(), u8_t, vbs), n128);
                cp.arena_mut().mk_eq_typed(b, lhs, rhs)
            };
            let u = cp.use_lemma(is_digest128_rep_unfold, is_unf_s, vec![], vec![(0, bs, wit)])?;
            cp.eq_mp_rev(u, len_eq)
        },
    )?;

    let digest128_len = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let u8_t = ty_bv8(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let d128 = ty_digest128(cp.arena_mut());
        let vd = cp.arena_mut().mk_fvar(0, d128);
        let rd = mk_rep_digest128(cp.arena_mut(), vd);
        let n128 = mk_nat_numeral(cp.arena_mut(), 128);
        let rp_s = cp.arena_mut().mk_app(cp.arena_mut().mk_const0(C_IS_DIGEST128_REP), rd);
        let rp = cp.ref_thm(digest128_bij.rep_prop, rp_s);
        let is_unf_s = {
            let vbs = cp.arena_mut().mk_fvar(0, bs);
            let lhs = cp.arena_mut().mk_app(cp.arena_mut().mk_const0(C_IS_DIGEST128_REP), vbs);
            let rhs = cp.arena_mut().mk_eq_typed(nat, mk_list_len(cp.arena_mut(), u8_t, vbs), n128);
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let u = cp.use_lemma(is_digest128_rep_unfold, is_unf_s, vec![], vec![(0, bs, rd)])?;
        cp.eq_mp(u, rp)
    })?;

    let digest128_zero_def = admit_def_const_safe(
        core,
        C_DIGEST128_ZERO,
        0,
        register_posix_disk_sigs,
        |a| {
            let u8_t = ty_bv8(a);
            let n128 = mk_nat_numeral(a, 128);
            let z8 = mk_bv8_zero(a);
            Ok(mk_abs_digest128(a, mk_list_replicate(a, u8_t, n128, z8)))
        },
    )?;

    // 2. COLLISION_FREE_ON h seen := ∀ x y. (LIST_MEM x seen ∧ LIST_MEM y seen ∧ h x = h y) ==> x = y
    let cf_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let bs = ty_bytes(a);
        let d128 = ty_digest128(a);
        let h_ty = ty_hash_fn(a);
        let seen_ty = ty_list(a, bs);
        let vh = a.mk_fvar(0, h_ty);
        let vs = a.mk_fvar(1, seen_ty);
        let vx = a.mk_fvar(2, bs);
        let vy = a.mk_fvar(3, bs);
        let mx = mk_list_mem(a, bs, vx, vs);
        let my = mk_list_mem(a, bs, vy, vs);
        let heq = a.mk_eq_typed(d128, a.mk_app(vh, vx), a.mk_app(vh, vy));
        let conj2 = mk_c_and(a, my, heq);
        let hyp = mk_c_and(a, mx, conj2);
        let xeq = a.mk_eq_typed(bs, vx, vy);
        let imp = mk_c_imp(a, hyp, xeq);
        let all_y = mk_c_forall(a, 3, bs, imp);
        let all_xy = mk_c_forall(a, 2, bs, all_y);
        Ok(mk_lam_many(a, &[(0, h_ty), (1, seen_ty)], all_xy))
    };
    let collision_free_on_def =
        admit_def_const_safe(core, C_COLLISION_FREE_ON, 0, register_posix_disk_sigs, cf_rhs)?;
    let collision_free_on_unfold = admit_unfold_safe(
        core,
        C_COLLISION_FREE_ON,
        0,
        collision_free_on_def,
        |a| vec![ty_hash_fn(a), ty_list(a, ty_bytes(a))],
        register_posix_disk_sigs,
        cf_rhs,
    )?;

    // Contrapositive: COLLISION_FREE_ON h seen ==> Mem x seen ==> Mem y seen ==> ¬(x = y) ==> ¬(h x = h y)
    let collision_free_on_neq = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let bs = ty_bytes(cp.arena_mut());
        let d128 = ty_digest128(cp.arena_mut());
        let h_ty = ty_hash_fn(cp.arena_mut());
        let seen_ty = ty_list(cp.arena_mut(), bs);
        let vh = cp.arena_mut().mk_fvar(0, h_ty);
        let vs = cp.arena_mut().mk_fvar(1, seen_ty);
        let vx = cp.arena_mut().mk_fvar(2, bs);
        let vy = cp.arena_mut().mk_fvar(3, bs);
        let cf_tm = mk_collision_free_on(cp.arena_mut(), vh, vs);
        let mx = mk_list_mem(cp.arena_mut(), bs, vx, vs);
        let my = mk_list_mem(cp.arena_mut(), bs, vy, vs);
        let xeq = cp.arena_mut().mk_eq_typed(bs, vx, vy);
        let neq_xy = mk_c_not(cp.arena_mut(), xeq);
        let heq = cp.arena_mut().mk_eq_typed(d128, cp.arena_mut().mk_app(vh, vx), cp.arena_mut().mk_app(vh, vy));

        let unf_s = {
            let zx = cp.arena_mut().mk_fvar(4, bs);
            let zy = cp.arena_mut().mk_fvar(5, bs);
            let zmx = mk_list_mem(cp.arena_mut(), bs, zx, vs);
            let zmy = mk_list_mem(cp.arena_mut(), bs, zy, vs);
            let zheq = cp.arena_mut().mk_eq_typed(d128, cp.arena_mut().mk_app(vh, zx), cp.arena_mut().mk_app(vh, zy));
            let zhyp = mk_c_and(cp.arena_mut(), zmx, mk_c_and(cp.arena_mut(), zmy, zheq));
            let zxeq = cp.arena_mut().mk_eq_typed(bs, zx, zy);
            let zimp = mk_c_imp(cp.arena_mut(), zhyp, zxeq);
            let rhs = mk_c_forall(cp.arena_mut(), 4, bs, mk_c_forall(cp.arena_mut(), 5, bs, zimp));
            cp.arena_mut().mk_eq_typed(b, cf_tm, rhs)
        };
        let u = cp.ref_thm(collision_free_on_unfold, unf_s);
        let h_cf = cp.assume(cf_tm);
        let h_mx = cp.assume(mx);
        let h_my = cp.assume(my);
        let h_neq = cp.assume(neq_xy);
        let h_heq = cp.assume(heq);

        let all_xy = cp.eq_mp(u, h_cf)?;
        let imp = cp.forall_elim_many(l, all_xy, &[vx, vy])?;
        let c2 = cp.conj(l, h_my, h_heq)?;
        let c1 = cp.conj(l, h_mx, c2)?;
        let got_eq = cp.mp(l, imp, c1)?;
        let fls = cp.not_elim(l, h_neq, got_eq)?;
        let not_heq = cp.not_intro(l, heq, fls)?;
        cp.disch_many(l, &[cf_tm, mx, my, neq_xy], not_heq)
    })?;

    // 3. Sector512 (Vector 512 Bv8)
    let sector512_rec = admit_record_def_type(
        core,
        l,
        TY_SECTOR512,
        C_ABS_SECTOR512,
        C_REP_SECTOR512,
        C_MK_SECTOR512,
        &[C_SEC512_BYTE],
        register_posix_disk_sigs,
        |a| {
            let nat = ty_nat(a);
            let u8_t = ty_bv8(a);
            vec![a.ty_fun(nat, u8_t)]
        },
    )?;

    let sector512_zero_def = admit_def_const_safe(
        core,
        C_SECTOR512_ZERO,
        0,
        register_posix_disk_sigs,
        |a| {
            let nat = ty_nat(a);
            let z8 = mk_bv8_zero(a);
            Ok(mk_sector512(a, a.mk_abs(nat, z8)))
        },
    )?;

    let tear512_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let u8_t = ty_bv8(a);
        let s512 = ty_sector512(a);
        let vo = a.mk_fvar(0, s512);
        let vn = a.mk_fvar(1, s512);
        let vc = a.mk_fvar(2, nat);
        let vi = a.mk_fvar(3, nat);
        let lt = mk_nat_lt(a, vi, vc);
        let b_new = mk_sec512_byte(a, vn, vi);
        let b_old = mk_sec512_byte(a, vo, vi);
        let body = mk_sector512(a, mk_lam(a, 3, nat, mk_c_cond(a, u8_t, lt, b_new, b_old)));
        Ok(mk_lam_many(a, &[(0, s512), (1, s512), (2, nat)], body))
    };
    let tear_sector512_def = admit_def_const_safe(
        core,
        C_TEAR_SECTOR512,
        0,
        register_posix_disk_sigs,
        tear512_rhs,
    )?;
    let tear_sector512_unfold = admit_unfold_safe(
        core,
        C_TEAR_SECTOR512,
        0,
        tear_sector512_def,
        |a| vec![ty_sector512(a), ty_sector512(a), ty_nat(a)],
        register_posix_disk_sigs,
        tear512_rhs,
    )?;

    let s512_to_bs_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let u8_t = ty_bv8(a);
        let s512 = ty_sector512(a);
        let vs = a.mk_fvar(0, s512);
        let nz = mk_nat_zero(a);
        let n512 = mk_nat_numeral(a, 512);
        let f = a.mk_app(a.mk_const0(C_SEC512_BYTE), vs);
        let body = mk_tabulate_from(a, u8_t, nz, n512, f);
        Ok(mk_lam(a, 0, s512, body))
    };
    let sector512_to_bytes_def = admit_def_const_safe(
        core,
        C_SECTOR512_TO_BYTES,
        0,
        register_posix_disk_sigs,
        s512_to_bs_rhs,
    )?;
    let sector512_to_bytes_unfold = admit_unfold_safe(
        core,
        C_SECTOR512_TO_BYTES,
        0,
        sector512_to_bytes_def,
        |a| vec![ty_sector512(a)],
        register_posix_disk_sigs,
        s512_to_bs_rhs,
    )?;

    let bs_to_s512_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let u8_t = ty_bv8(a);
        let bs = ty_bytes(a);
        let vbs = a.mk_fvar(0, bs);
        let vi = a.mk_fvar(1, nat);
        let z8 = mk_bv8_zero(a);
        let f = mk_lam(a, 1, nat, mk_list_nth_or(a, u8_t, z8, vi, vbs));
        Ok(mk_lam(a, 0, bs, mk_sector512(a, f)))
    };
    let bytes_to_sector512_def = admit_def_const_safe(
        core,
        C_BYTES_TO_SECTOR512,
        0,
        register_posix_disk_sigs,
        bs_to_s512_rhs,
    )?;
    let bytes_to_sector512_unfold = admit_unfold_safe(
        core,
        C_BYTES_TO_SECTOR512,
        0,
        bytes_to_sector512_def,
        |a| vec![ty_bytes(a)],
        register_posix_disk_sigs,
        bs_to_s512_rhs,
    )?;

    // LIST_LEN bs <= 512 ==> ∃ pad. SECTOR512_TO_BYTES (BYTES_TO_SECTOR512 bs) = APPEND bs pad
    let sector512_roundtrip_prefix = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let u8_t = ty_bv8(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let s512 = ty_sector512(cp.arena_mut());
        let nf = cp.arena_mut().ty_fun(nat, u8_t);
        let vbs = cp.arena_mut().mk_fvar(0, bs);
        let vpad = cp.arena_mut().mk_fvar(1, bs);
        let vk = cp.arena_mut().mk_fvar(2, nat);
        let vi = cp.arena_mut().mk_fvar(3, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let n512 = mk_nat_numeral(cp.arena_mut(), 512);
        let z8 = mk_bv8_zero(cp.arena_mut());

        let len_bs = mk_list_len(cp.arena_mut(), u8_t, vbs);
        let hyp = mk_nat_le(cp.arena_mut(), len_bs, n512);
        let h_le = cp.assume(hyp);
        let u_le = cp.nat_le_unfold(na, len_bs, n512);
        let ex_k = cp.eq_mp(u_le, h_le)?; // ∃ k. len_bs + k = 512

        let k_eq_tm = cp.arena_mut().mk_eq_typed(nat, mk_nat_add(cp.arena_mut(), len_bs, vk), n512);
        let h_k = cp.assume(k_eq_tm);
        let h_k_sym = cp.sym(h_k)?; // 512 = len_bs + k

        let s_enc = mk_bytes_to_sector512(cp.arena_mut(), vbs);
        let lhs = mk_sector512_to_bytes(cp.arena_mut(), s_enc);
        let f_bs = mk_lam(cp.arena_mut(), 3, nat, mk_list_nth_or(cp.arena_mut(), u8_t, z8, vi, vbs));

        // Unfold sector512_to_bytes, bytes_to_sector512, and proj_mk
        let u1_s = {
            let zs = cp.arena_mut().mk_fvar(0, s512);
            let fz = cp.arena_mut().mk_app(cp.arena_mut().mk_const0(C_SEC512_BYTE), zs);
            cp.arena_mut().mk_eq_typed(
                bs,
                mk_sector512_to_bytes(cp.arena_mut(), zs),
                mk_tabulate_from(cp.arena_mut(), u8_t, nz, n512, fz),
            )
        };
        let u1 = cp.use_lemma(sector512_to_bytes_unfold, u1_s, vec![], vec![(0, s512, s_enc)])?;
        let u2_s = {
            let zbs = cp.arena_mut().mk_fvar(0, bs);
            let zf = mk_lam(cp.arena_mut(), 3, nat, mk_list_nth_or(cp.arena_mut(), u8_t, z8, vi, zbs));
            cp.arena_mut().mk_eq_typed(bs_to_s512_ty(cp.arena_mut()), mk_bytes_to_sector512(cp.arena_mut(), zbs), mk_sector512(cp.arena_mut(), zf))
        };
        let u2 = cp.ref_thm(bytes_to_sector512_unfold, u2_s);
        let sec_byte_c = cp.arena_mut().mk_const0(C_SEC512_BYTE);
        let p1 = cp.app_eq(sec_byte_c, u2)?;
        let pm = cp_rec_proj_mk(cp, &sector512_rec, 0, C_MK_SECTOR512, C_SEC512_BYTE, &[nf], &[f_bs])?;
        let f_eq = cp.trans(p1, pm)?;

        let tab_c = cp.arena_mut().mk_const(C_TABULATE_FROM, vec![u8_t]);
        let r_z = cp.refl(nz)?;
        let s2 = cp.app_many_eq(tab_c, &[r_z, h_k_sym, f_eq])?; // = tabulate_from 0 (len_bs + k) f_bs

        let split_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let l0 = ty_list(cp.arena_mut(), tv0);
            let nf0 = cp.arena_mut().ty_fun(nat, tv0);
            let zn = cp.arena_mut().mk_fvar(0, nat);
            let zm = cp.arena_mut().mk_fvar(1, nat);
            let zs = cp.arena_mut().mk_fvar(2, nat);
            let zf = cp.arena_mut().mk_fvar(3, nf0);
            let t_lhs = mk_tabulate_from(cp.arena_mut(), tv0, zs, mk_nat_add(cp.arena_mut(), zn, zm), zf);
            let t_rhs = mk_append(
                cp.arena_mut(),
                tv0,
                mk_tabulate_from(cp.arena_mut(), tv0, zs, zn, zf),
                mk_tabulate_from(cp.arena_mut(), tv0, mk_nat_add(cp.arena_mut(), zs, zn), zm, zf),
            );
            cp.arena_mut().mk_eq_typed(l0, t_lhs, t_rhs)
        };
        let s3 = cp.use_lemma(
            lc.tabulate_from_split,
            split_s,
            vec![(0, u8_t)],
            vec![(0, nat, len_bs), (1, nat, vk), (2, nat, nz), (3, nf, f_bs)],
        )?;

        let tln_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let l0 = ty_list(cp.arena_mut(), tv0);
            let zd = cp.arena_mut().mk_fvar(0, tv0);
            let zxs = cp.arena_mut().mk_fvar(1, l0);
            let zi = cp.arena_mut().mk_fvar(4, nat);
            let zf = mk_lam(cp.arena_mut(), 4, nat, mk_list_nth_or(cp.arena_mut(), tv0, zd, zi, zxs));
            let t_lhs = mk_tabulate_from(cp.arena_mut(), tv0, nz, mk_list_len(cp.arena_mut(), tv0, zxs), zf);
            cp.arena_mut().mk_eq_typed(l0, t_lhs, zxs)
        };
        let s4_l = cp.use_lemma(
            lc.tabulate_list_nth_or,
            tln_s,
            vec![(0, u8_t)],
            vec![(0, u8_t, z8), (1, bs, vbs)],
        )?;
        let pad_tm = mk_tabulate_from(
            cp.arena_mut(),
            u8_t,
            mk_nat_add(cp.arena_mut(), nz, len_bs),
            vk,
            f_bs,
        );
        let app_c = cp.arena_mut().mk_const(C_APPEND, vec![u8_t]);
        let r_pad = cp.refl(pad_tm)?;
        let s4 = cp.app2_eq(app_c, s4_l, r_pad)?;
        let full_eq = cp.trans_chain(&[u1, s2, s3, s4])?;

        let ex_pred = mk_lam(
            cp.arena_mut(),
            1,
            bs,
            cp.arena_mut().mk_eq_typed(bs, lhs, mk_append(cp.arena_mut(), u8_t, vbs, vpad)),
        );
        let ex_pad = cp.exists_intro(l, bs, ex_pred, pad_tm, full_eq)?;
        let elim = cp.exists_elim(l, ex_k, 2, nat, ex_pad)?;
        cp.disch(l, hyp, elim)
    })?;

    // 4. Sector4K (Vector 8 Sector512)
    let sector4k_rec = admit_record_def_type(
        core,
        l,
        TY_SECTOR4K,
        C_ABS_SECTOR4K,
        C_REP_SECTOR4K,
        C_MK_SECTOR4K,
        &[C_SEC4K_SUB],
        register_posix_disk_sigs,
        |a| {
            let nat = ty_nat(a);
            let s512 = ty_sector512(a);
            vec![a.ty_fun(nat, s512)]
        },
    )?;

    let sector4k_zero_def = admit_def_const_safe(
        core,
        C_SECTOR4K_ZERO,
        0,
        register_posix_disk_sigs,
        |a| {
            let nat = ty_nat(a);
            let z512 = mk_sector512_zero(a);
            Ok(mk_sector4k(a, a.mk_abs(nat, z512)))
        },
    )?;

    // tear_sector4k old4k new4k sub_mask tear_idx cut:
    //   mk_sector4k (λk.
    //     COND (k = tear_idx ∧ 0 < cut ∧ cut < 512)
    //       (tear_sector512 (sec4k_sub old4k k) (sec4k_sub new4k k) cut)
    //       (COND (sub_mask k) (sec4k_sub new4k k) (sec4k_sub old4k k)))
    let tear4k_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let b = a.ty_bool();
        let nat = ty_nat(a);
        let s512 = ty_sector512(a);
        let s4k = ty_sector4k(a);
        let mask_ty = a.ty_fun(nat, b);
        let vo = a.mk_fvar(0, s4k);
        let vn = a.mk_fvar(1, s4k);
        let vm = a.mk_fvar(2, mask_ty);
        let vt = a.mk_fvar(3, nat);
        let vc = a.mk_fvar(4, nat);
        let vk = a.mk_fvar(5, nat);
        let nz = mk_nat_zero(a);
        let n512 = mk_nat_numeral(a, 512);
        let c1 = a.mk_eq_typed(nat, vk, vt);
        let c2 = mk_nat_lt(a, nz, vc);
        let c3 = mk_nat_lt(a, vc, n512);
        let cond_tear = mk_c_and(a, c1, mk_c_and(a, c2, c3));
        let sub_o = mk_sec4k_sub(a, vo, vk);
        let sub_n = mk_sec4k_sub(a, vn, vk);
        let torn = mk_tear_sector512(a, sub_o, sub_n, vc);
        let whole = mk_c_cond(a, s512, a.mk_app(vm, vk), sub_n, sub_o);
        let inner = mk_c_cond(a, s512, cond_tear, torn, whole);
        let body = mk_sector4k(a, mk_lam(a, 5, nat, inner));
        Ok(mk_lam_many(
            a,
            &[(0, s4k), (1, s4k), (2, mask_ty), (3, nat), (4, nat)],
            body,
        ))
    };
    let tear_sector4k_def = admit_def_const_safe(
        core,
        C_TEAR_SECTOR4K,
        0,
        register_posix_disk_sigs,
        tear4k_rhs,
    )?;
    let tear_sector4k_unfold = admit_unfold_safe(
        core,
        C_TEAR_SECTOR4K,
        0,
        tear_sector4k_def,
        |a| {
            let b = a.ty_bool();
            let nat = ty_nat(a);
            let s4k = ty_sector4k(a);
            vec![s4k, s4k, a.ty_fun(nat, b), nat, nat]
        },
        register_posix_disk_sigs,
        tear4k_rhs,
    )?;

    let corrupt_sector_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let s4k = ty_sector4k(a);
        let vo = a.mk_fvar(0, s4k);
        let vc = a.mk_fvar(1, s4k);
        let eq = a.mk_eq_typed(s4k, vc, vo);
        Ok(mk_lam_many(a, &[(0, s4k), (1, s4k)], mk_c_not(a, eq)))
    };
    let corrupt_sector_def = admit_def_const_safe(
        core,
        C_CORRUPT_SECTOR,
        0,
        register_posix_disk_sigs,
        corrupt_sector_rhs,
    )?;
    let corrupt_sector_unfold = admit_unfold_safe(
        core,
        C_CORRUPT_SECTOR,
        0,
        corrupt_sector_def,
        |a| vec![ty_sector4k(a), ty_sector4k(a)],
        register_posix_disk_sigs,
        corrupt_sector_rhs,
    )?;

    // SECTOR4K_TO_BYTES s4k := APPEND (s512_to_bs (sub 0)) (APPEND ... (s512_to_bs (sub 7)))
    let s4k_to_bs_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let u8_t = ty_bv8(a);
        let s4k = ty_sector4k(a);
        let vs = a.mk_fvar(0, s4k);
        let chunk = |a: &mut HolArena, k: u128| {
            let nk = mk_nat_numeral(a, k);
            mk_sector512_to_bytes(a, mk_sec4k_sub(a, vs, nk))
        };
        let mut cur = chunk(a, 7);
        for k in (0..7).rev() {
            let c = chunk(a, k);
            cur = mk_append(a, u8_t, c, cur);
        }
        Ok(mk_lam(a, 0, s4k, cur))
    };
    let sector4k_to_bytes_def = admit_def_const_safe(
        core,
        C_SECTOR4K_TO_BYTES,
        0,
        register_posix_disk_sigs,
        s4k_to_bs_rhs,
    )?;
    let sector4k_to_bytes_unfold = admit_unfold_safe(
        core,
        C_SECTOR4K_TO_BYTES,
        0,
        sector4k_to_bytes_def,
        |a| vec![ty_sector4k(a)],
        register_posix_disk_sigs,
        s4k_to_bs_rhs,
    )?;

    // BYTES_TO_SECTOR4K bs := mk_sector4k (λk. bytes_to_sector512 (LIST_DROP (k * 512) bs))
    let bs_to_s4k_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let u8_t = ty_bv8(a);
        let bs = ty_bytes(a);
        let vbs = a.mk_fvar(0, bs);
        let vk = a.mk_fvar(1, nat);
        let n512 = mk_nat_numeral(a, 512);
        let off = mk_nat_mul(a, vk, n512);
        let sl = mk_list_drop(a, u8_t, off, vbs);
        let sub = mk_bytes_to_sector512(a, sl);
        Ok(mk_lam(a, 0, bs, mk_sector4k(a, mk_lam(a, 1, nat, sub))))
    };
    let bytes_to_sector4k_def = admit_def_const_safe(
        core,
        C_BYTES_TO_SECTOR4K,
        0,
        register_posix_disk_sigs,
        bs_to_s4k_rhs,
    )?;
    let bytes_to_sector4k_unfold = admit_unfold_safe(
        core,
        C_BYTES_TO_SECTOR4K,
        0,
        bytes_to_sector4k_def,
        |a| vec![ty_bytes(a)],
        register_posix_disk_sigs,
        bs_to_s4k_rhs,
    )?;

    // LIST_LEN bs <= 512 ==> ∃ pad. SECTOR4K_TO_BYTES (BYTES_TO_SECTOR4K bs) = APPEND bs pad
    let sector4k_roundtrip_prefix = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let u8_t = ty_bv8(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let s512 = ty_sector512(cp.arena_mut());
        let s4k = ty_sector4k(cp.arena_mut());
        let s4k_fn = cp.arena_mut().ty_fun(nat, s512);
        let vbs = cp.arena_mut().mk_fvar(0, bs);
        let vpad = cp.arena_mut().mk_fvar(1, bs);
        let vk = cp.arena_mut().mk_fvar(2, nat);
        let nz = mk_nat_zero(cp.arena_mut());
        let n512 = mk_nat_numeral(cp.arena_mut(), 512);

        let len_bs = mk_list_len(cp.arena_mut(), u8_t, vbs);
        let hyp = mk_nat_le(cp.arena_mut(), len_bs, n512);
        let h_le = cp.assume(hyp);

        // From sector512_roundtrip_prefix: ∃ p512. s512_to_bs (bs_to_s512 bs) = APPEND bs p512
        let r512_s = {
            let zbs = cp.arena_mut().mk_fvar(0, bs);
            let zp = cp.arena_mut().mk_fvar(1, bs);
            let h = mk_nat_le(cp.arena_mut(), mk_list_len(cp.arena_mut(), u8_t, zbs), n512);
            let lhs = mk_sector512_to_bytes(cp.arena_mut(), mk_bytes_to_sector512(cp.arena_mut(), zbs));
            let eq = cp.arena_mut().mk_eq_typed(bs, lhs, mk_append(cp.arena_mut(), u8_t, zbs, zp));
            mk_c_imp(cp.arena_mut(), h, mk_c_exists(cp.arena_mut(), 1, bs, eq))
        };
        let r512 = cp.ref_thm(sector512_roundtrip_prefix, r512_s);
        let ex_p512 = cp.mp(l, r512, h_le)?;

        let s_enc = mk_bytes_to_sector4k(cp.arena_mut(), vbs);
        let lhs = mk_sector4k_to_bytes(cp.arena_mut(), s_enc);

        // Unfold sector4k_to_bytes s_enc = APPEND (s512_to_bs (sub s_enc 0)) rest7
        let rest7 = {
            let chunk = |a: &mut HolArena, k: u128| {
                let nk = mk_nat_numeral(a, k);
                mk_sector512_to_bytes(a, mk_sec4k_sub(a, s_enc, nk))
            };
            let mut cur = chunk(cp.arena_mut(), 7);
            for k in (1..7).rev() {
                let c = chunk(cp.arena_mut(), k);
                cur = mk_append(cp.arena_mut(), u8_t, c, cur);
            }
            cur
        };
        let u1_s = {
            let zs = cp.arena_mut().mk_fvar(0, s4k);
            let chunk = |a: &mut HolArena, k: u128| {
                let nk = mk_nat_numeral(a, k);
                mk_sector512_to_bytes(a, mk_sec4k_sub(a, zs, nk))
            };
            let mut cur = chunk(cp.arena_mut(), 7);
            for k in (0..7).rev() {
                let c = chunk(cp.arena_mut(), k);
                cur = mk_append(cp.arena_mut(), u8_t, c, cur);
            }
            cp.arena_mut().mk_eq_typed(bs, mk_sector4k_to_bytes(cp.arena_mut(), zs), cur)
        };
        let u1 = cp.use_lemma(sector4k_to_bytes_unfold, u1_s, vec![], vec![(0, s4k, s_enc)])?;

        // Show sub s_enc 0 = bytes_to_sector512 vbs
        let f_s4k = mk_lam(
            cp.arena_mut(),
            2,
            nat,
            mk_bytes_to_sector512(
                cp.arena_mut(),
                mk_list_drop(cp.arena_mut(), u8_t, mk_nat_mul(cp.arena_mut(), vk, n512), vbs),
            ),
        );
        let u2_s = {
            let zbs = cp.arena_mut().mk_fvar(0, bs);
            let zf = mk_lam(
                cp.arena_mut(),
                2,
                nat,
                mk_bytes_to_sector512(
                    cp.arena_mut(),
                    mk_list_drop(cp.arena_mut(), u8_t, mk_nat_mul(cp.arena_mut(), vk, n512), zbs),
                ),
            );
            cp.arena_mut().mk_eq_typed(s4k, mk_bytes_to_sector4k(cp.arena_mut(), zbs), mk_sector4k(cp.arena_mut(), zf))
        };
        let u2 = cp.ref_thm(bytes_to_sector4k_unfold, u2_s);
        let sub_c = cp.arena_mut().mk_const0(C_SEC4K_SUB);
        let r_z = cp.refl(nz)?;
        let p1 = cp.app2_eq(sub_c, u2, r_z)?;
        let pm = cp_rec_proj_mk(cp, &sector4k_rec, 0, C_MK_SECTOR4K, C_SEC4K_SUB, &[s4k_fn], &[f_s4k])?;
        let p2 = cp.mk_comb(pm, r_z)?;
        let p3 = cp.beta(f_s4k, nz)?;
        let mz = cp.nat_mul_zero_l(na, n512);
        let drop_c = cp.arena_mut().mk_const(C_LIST_DROP, vec![u8_t]);
        let r_bs = cp.refl(vbs)?;
        let p4 = cp.app2_eq(drop_c, mz, r_bs)?;
        let dz_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let l0 = ty_list(cp.arena_mut(), tv0);
            let zxs = cp.arena_mut().mk_fvar(1, l0);
            cp.arena_mut().mk_eq_typed(l0, mk_list_drop(cp.arena_mut(), tv0, nz, zxs), zxs)
        };
        let dz = cp.use_lemma(lc.list_drop_zero, dz_s, vec![(0, u8_t)], vec![(1, bs, vbs)])?;
        let d_eq = cp.trans(p4, dz)?;
        let b2s_c = cp.arena_mut().mk_const0(C_BYTES_TO_SECTOR512);
        let p5 = cp.app_eq(b2s_c, d_eq)?;
        let sub0_eq = cp.trans_chain(&[p1, p2, p3, p5])?; // sub s_enc 0 = bytes_to_sector512 vbs

        let s512_c = cp.arena_mut().mk_const0(C_SECTOR512_TO_BYTES);
        let c0_eq = cp.app_eq(s512_c, sub0_eq)?;

        let p512_eq_tm = cp.arena_mut().mk_eq_typed(
            bs,
            mk_sector512_to_bytes(cp.arena_mut(), mk_bytes_to_sector512(cp.arena_mut(), vbs)),
            mk_append(cp.arena_mut(), u8_t, vbs, vpad),
        );
        let h_p512 = cp.assume(p512_eq_tm);
        let c0_app = cp.trans(c0_eq, h_p512)?;
        let app_c = cp.arena_mut().mk_const(C_APPEND, vec![u8_t]);
        let r_rest7 = cp.refl(rest7)?;
        let s2 = cp.app2_eq(app_c, c0_app, r_rest7)?;
        let assoc_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let l0 = ty_list(cp.arena_mut(), tv0);
            let zx = cp.arena_mut().mk_fvar(0, l0);
            let zy = cp.arena_mut().mk_fvar(1, l0);
            let zz = cp.arena_mut().mk_fvar(2, l0);
            let a1 = mk_append(cp.arena_mut(), tv0, mk_append(cp.arena_mut(), tv0, zx, zy), zz);
            let a2 = mk_append(cp.arena_mut(), tv0, zx, mk_append(cp.arena_mut(), tv0, zy, zz));
            cp.arena_mut().mk_eq_typed(l0, a1, a2)
        };
        let assoc = cp.use_lemma(
            lc.list_append_assoc,
            assoc_s,
            vec![(0, u8_t)],
            vec![(0, bs, vbs), (1, bs, vpad), (2, bs, rest7)],
        )?;
        let full_eq = cp.trans_chain(&[u1, s2, assoc])?;
        let pad_tot = mk_append(cp.arena_mut(), u8_t, vpad, rest7);
        let vq = cp.arena_mut().mk_fvar(5, bs);
        let ex_pred = mk_lam(
            cp.arena_mut(),
            5,
            bs,
            cp.arena_mut().mk_eq_typed(bs, lhs, mk_append(cp.arena_mut(), u8_t, vbs, vq)),
        );
        let ex_tot = cp.exists_intro(l, bs, ex_pred, pad_tot, full_eq)?;
        let elim = cp.exists_elim(l, ex_p512, 1, bs, ex_tot)?;
        cp.disch(l, hyp, elim)
    })?;

    // 5. FailEvent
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
        register_posix_disk_sigs,
        |a| vec![ty_bv64(a), ty_bv8(a), ty_bv32(a), ty_bytes(a)],
    )?;

    // 6. FdTarget
    let fd_target_rec = admit_record_def_type(
        core,
        l,
        TY_FD_TARGET,
        C_ABS_FD_TARGET,
        C_REP_FD_TARGET,
        C_MK_FD_TARGET,
        &[C_FD_TARGET_SUM],
        register_posix_disk_sigs,
        |a| vec![ty_fd_target_rep(a)],
    )?;

    let fd_file_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let u32_t = ty_bv32(a);
        let fp = ty_fd_file_payload(a);
        let vi = a.mk_fvar(0, nat);
        let vp = a.mk_fvar(1, nat);
        let vf = a.mk_fvar(2, u32_t);
        let p1 = mk_pair(a, nat, u32_t, vp, vf);
        let p0 = mk_pair(a, nat, ty_pair(a, nat, u32_t), vi, p1);
        let inl = mk_inl(a, fp, nat, p0);
        let body = a.mk_app(a.mk_const0(C_MK_FD_TARGET), inl);
        Ok(mk_lam_many(a, &[(0, nat), (1, nat), (2, u32_t)], body))
    };
    let fd_file_def =
        admit_def_const_safe(core, C_FD_FILE, 0, register_posix_disk_sigs, fd_file_rhs)?;
    let fd_file_unfold = admit_unfold_safe(
        core,
        C_FD_FILE,
        0,
        fd_file_def,
        |a| vec![ty_nat(a), ty_nat(a), ty_bv32(a)],
        register_posix_disk_sigs,
        fd_file_rhs,
    )?;

    let fd_dir_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let fp = ty_fd_file_payload(a);
        let vd = a.mk_fvar(0, nat);
        let inr = mk_inr(a, fp, nat, vd);
        let body = a.mk_app(a.mk_const0(C_MK_FD_TARGET), inr);
        Ok(mk_lam(a, 0, nat, body))
    };
    let fd_dir_def = admit_def_const_safe(core, C_FD_DIR, 0, register_posix_disk_sigs, fd_dir_rhs)?;
    let fd_dir_unfold = admit_unfold_safe(
        core,
        C_FD_DIR,
        0,
        fd_dir_def,
        |a| vec![ty_nat(a)],
        register_posix_disk_sigs,
        fd_dir_rhs,
    )?;

    let fd_case_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let u32_t = ty_bv32(a);
        let tv0 = a.ty_var(0);
        let fdt = ty_fd_target(a);
        let fp = ty_fd_file_payload(a);
        let p1_ty = ty_pair(a, nat, u32_t);
        let ff_ty = ty_fun_many(a, &[nat, nat, u32_t], tv0);
        let fd_ty = a.ty_fun(nat, tv0);
        let vff = a.mk_fvar(0, ff_ty);
        let vfd = a.mk_fvar(1, fd_ty);
        let vt = a.mk_fvar(2, fdt);
        let vp = a.mk_fvar(3, fp);
        let ino = mk_fst(a, nat, p1_ty, vp);
        let rest = mk_snd(a, nat, p1_ty, vp);
        let pos = mk_fst(a, nat, u32_t, rest);
        let flg = mk_snd(a, nat, u32_t, rest);
        let on_l = mk_lam(a, 3, fp, mk_app3(a, vff, ino, pos, flg));
        let sum_val = a.mk_app(a.mk_const0(C_FD_TARGET_SUM), vt);
        let body = mk_sum_case(a, fp, nat, tv0, on_l, vfd, sum_val);
        Ok(mk_lam_many(a, &[(0, ff_ty), (1, fd_ty), (2, fdt)], body))
    };
    let fd_case_def =
        admit_def_const_safe(core, C_FD_CASE, 1, register_posix_disk_sigs, fd_case_rhs)?;
    let fd_case_unfold = admit_unfold_safe(
        core,
        C_FD_CASE,
        1,
        fd_case_def,
        |a| {
            let nat = ty_nat(a);
            let u32_t = ty_bv32(a);
            let tv0 = a.ty_var(0);
            vec![
                ty_fun_many(a, &[nat, nat, u32_t], tv0),
                a.ty_fun(nat, tv0),
                ty_fd_target(a),
            ]
        },
        register_posix_disk_sigs,
        fd_case_rhs,
    )?;

    let fd_file_neq_dir = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let u32_t = ty_bv32(cp.arena_mut());
        let fdt = ty_fd_target(cp.arena_mut());
        let fp = ty_fd_file_payload(cp.arena_mut());
        let fdt_rep = ty_fd_target_rep(cp.arena_mut());
        let vi = cp.arena_mut().mk_fvar(0, nat);
        let vp = cp.arena_mut().mk_fvar(1, nat);
        let vf = cp.arena_mut().mk_fvar(2, u32_t);
        let vd = cp.arena_mut().mk_fvar(3, nat);
        let ff = mk_fd_file(cp.arena_mut(), vi, vp, vf);
        let fd = mk_fd_dir(cp.arena_mut(), vd);
        let hyp = cp.arena_mut().mk_eq_typed(fdt, ff, fd);
        let h = cp.assume(hyp);
        let sum_c = cp.arena_mut().mk_const0(C_FD_TARGET_SUM);
        let s1 = cp.app_eq(sum_c, h)?;

        let p1 = mk_pair(cp.arena_mut(), nat, u32_t, vp, vf);
        let p0 = mk_pair(cp.arena_mut(), nat, ty_pair(cp.arena_mut(), nat, u32_t), vi, p1);
        let inl_p = mk_inl(cp.arena_mut(), fp, nat, p0);
        let inr_d = mk_inr(cp.arena_mut(), fp, nat, vd);

        let uf_s = cp.arena_mut().mk_eq_typed(
            fdt,
            ff,
            cp.arena_mut().mk_app(cp.arena_mut().mk_const0(C_MK_FD_TARGET), inl_p),
        );
        let uf = cp.ref_thm(fd_file_unfold, uf_s);
        let ud_s = {
            let zd = cp.arena_mut().mk_fvar(0, nat);
            let zinr = mk_inr(cp.arena_mut(), fp, nat, zd);
            cp.arena_mut().mk_eq_typed(
                fdt,
                mk_fd_dir(cp.arena_mut(), zd),
                cp.arena_mut().mk_app(cp.arena_mut().mk_const0(C_MK_FD_TARGET), zinr),
            )
        };
        let ud = cp.use_lemma(fd_dir_unfold, ud_s, vec![], vec![(0, nat, vd)])?;

        let pf = cp.trans(
            cp.app_eq(sum_c, uf)?,
            cp_rec_proj_mk(cp, &fd_target_rec, 0, C_MK_FD_TARGET, C_FD_TARGET_SUM, &[fdt_rep], &[inl_p])?,
        )?;
        let pd = cp.trans(
            cp.app_eq(sum_c, ud)?,
            cp_rec_proj_mk(cp, &fd_target_rec, 0, C_MK_FD_TARGET, C_FD_TARGET_SUM, &[fdt_rep], &[inr_d])?,
        )?;
        let pf_s = cp.sym(pf)?;
        let inl_eq_inr = cp.trans_chain(&[pf_s, s1, pd])?;

        let neq_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let tv1 = cp.arena_mut().ty_var(1);
            let sm = ty_sum(cp.arena_mut(), tv0, tv1);
            let zx = cp.arena_mut().mk_fvar(0, tv0);
            let zy = cp.arena_mut().mk_fvar(1, tv1);
            let eq = cp.arena_mut().mk_eq_typed(sm, mk_inl(cp.arena_mut(), tv0, tv1, zx), mk_inr(cp.arena_mut(), tv0, tv1, zy));
            mk_c_not(cp.arena_mut(), eq)
        };
        let neq = cp.use_lemma(
            pc.sum_inl_neq_inr,
            neq_s,
            vec![(0, fp), (1, nat)],
            vec![(0, fp, p0), (1, nat, vd)],
        )?;
        let fls = cp.not_elim(l, neq, inl_eq_inr)?;
        cp.not_intro(l, hyp, fls)
    })?;

    // 7. PosixDisk (exact 8-field record)
    let posix_disk_rec = admit_record_def_type(
        core,
        l,
        TY_POSIX_DISK,
        C_ABS_POSIX_DISK,
        C_REP_POSIX_DISK,
        C_MK_POSIX_DISK,
        &[
            C_DISK_INODES,
            C_DISK_DURABLE_INODES,
            C_DISK_DIRTY_WRITES,
            C_DISK_DIR_ENTRIES,
            C_DISK_DURABLE_DIR,
            C_DISK_DIRTY_DIRS,
            C_DISK_OPEN_FDS,
            C_DISK_FAULT_LOG,
        ],
        register_posix_disk_sigs,
        |a| {
            let imap = ty_inode_map(a);
            let dw = ty_dirty_write(a);
            let dmap = ty_dir_map(a);
            let dd = ty_dirty_dir(a);
            let fdmap = ty_fd_map(a);
            let fe = ty_fail_event(a);
            vec![
                imap,
                imap,
                ty_list(a, dw),
                dmap,
                dmap,
                ty_list(a, dd),
                fdmap,
                ty_list(a, fe),
            ]
        },
    )?;

    // 8. CrashSchedule (6-field record) + HonestDrive predicate
    let crash_sched_rec = admit_record_def_type(
        core,
        l,
        TY_CRASH_SCHED,
        C_ABS_CRASH_SCHED,
        C_REP_CRASH_SCHED,
        C_MK_CRASH_SCHED,
        &[
            C_SCHED_WRITES,
            C_SCHED_SUB_MASK,
            C_SCHED_TEAR_IDX,
            C_SCHED_BYTE_CUT,
            C_SCHED_DIRS,
            C_SCHED_LYING_CORRUPT,
        ],
        register_posix_disk_sigs,
        |a| {
            let b = a.ty_bool();
            let nat = ty_nat(a);
            let s4k = ty_sector4k(a);
            let dw = ty_dirty_write(a);
            let dd = ty_dirty_dir(a);
            let mask_ty = ty_fun_many(a, &[nat, nat, nat], b);
            let idx_ty = ty_fun_many(a, &[nat, nat], nat);
            let lying_ty = ty_fun_many(a, &[nat, nat], ty_option(a, s4k));
            vec![
                ty_list(a, dw),
                mask_ty,
                idx_ty,
                idx_ty,
                ty_list(a, dd),
                lying_ty,
            ]
        },
    )?;

    let honest_drive_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let s4k = ty_sector4k(a);
        let os4k = ty_option(a, s4k);
        let sc = ty_crash_sched(a);
        let vs = a.mk_fvar(0, sc);
        let vi = a.mk_fvar(1, nat);
        let vk = a.mk_fvar(2, nat);
        let lc = mk_app2(a, mk_sched_lying_corrupt(a, vs), vi, vk);
        let eq = a.mk_eq_typed(os4k, lc, mk_none(a, s4k));
        let body = mk_c_forall(a, 1, nat, mk_c_forall(a, 2, nat, eq));
        Ok(mk_lam(a, 0, sc, body))
    };
    let honest_drive_def = admit_def_const_safe(
        core,
        C_HONEST_DRIVE,
        0,
        register_posix_disk_sigs,
        honest_drive_rhs,
    )?;
    let honest_drive_unfold = admit_unfold_safe(
        core,
        C_HONEST_DRIVE,
        0,
        honest_drive_def,
        |a| vec![ty_crash_sched(a)],
        register_posix_disk_sigs,
        honest_drive_rhs,
    )?;

    // 9. DiskOpTag enum (8 transitions)
    let disk_op_tag_enum = admit_enum_def_type(
        core,
        pc,
        TY_DISK_OP_TAG,
        C_IS_DISK_OP_TAG,
        C_ABS_DISK_OP_TAG,
        C_REP_DISK_OP_TAG,
        &[
            C_OP_FS_WRITE,
            C_OP_SPONT_FLUSH,
            C_OP_FS_FSYNC_FILE,
            C_OP_FS_CLOSE,
            C_OP_FS_RENAME,
            C_OP_FS_FSYNC_DIR,
            C_OP_LOG_FAULT,
            C_OP_CRASH,
        ],
        register_posix_disk_sigs,
    )?;

    Ok(CoreTypesHashes {
        collision_free_on_def,
        collision_free_on_unfold,
        collision_free_on_neq,
        is_digest128_rep_def,
        is_digest128_rep_unfold,
        digest128_bij,
        digest128_len,
        digest128_zero_def,
        sector512_rec,
        sector512_zero_def,
        tear_sector512_def,
        tear_sector512_unfold,
        sector512_to_bytes_def,
        sector512_to_bytes_unfold,
        bytes_to_sector512_def,
        bytes_to_sector512_unfold,
        sector512_roundtrip_prefix,
        sector4k_rec,
        sector4k_zero_def,
        tear_sector4k_def,
        tear_sector4k_unfold,
        corrupt_sector_def,
        corrupt_sector_unfold,
        sector4k_to_bytes_def,
        sector4k_to_bytes_unfold,
        bytes_to_sector4k_def,
        bytes_to_sector4k_unfold,
        sector4k_roundtrip_prefix,
        fail_event_rec,
        fd_target_rec,
        fd_file_def,
        fd_file_unfold,
        fd_dir_def,
        fd_dir_unfold,
        fd_case_def,
        fd_case_unfold,
        fd_file_neq_dir,
        posix_disk_rec,
        crash_sched_rec,
        honest_drive_def,
        honest_drive_unfold,
        disk_op_tag_enum,
    })
}

fn bs_to_s512_ty(a: &mut HolArena) -> TypeId {
    ty_sector512(a)
}

struct TransitionsHashes {
    inode_map_set_def: Hash,
    inode_map_set_unfold: Hash,
    inode_map_tear_def: Hash,
    inode_map_tear_unfold: Hash,
    apply_write_list_def: Hash,
    apply_write_list_unfold: Hash,
    apply_write_list_nil: Hash,
    apply_write_list_cons: Hash,
    apply_write_list_preserves_other: Hash,
    apply_crash_writes_def: Hash,
    apply_crash_writes_unfold: Hash,
    apply_crash_writes_nil: Hash,
    apply_crash_writes_cons: Hash,
    apply_crash_writes_preserves_other: Hash,
    apply_lying_corrupt_def: Hash,
    apply_lying_corrupt_unfold: Hash,
    apply_lying_corrupt_honest: Hash,
    apply_dir_list_def: Hash,
    apply_dir_list_unfold: Hash,
    apply_dir_list_nil: Hash,
    apply_dir_list_cons: Hash,
    apply_dir_list_preserves_other: Hash,
    apply_dir_list_binary_choice: Hash,
    disk_write_sector_def: Hash,
    disk_write_sector_unfold: Hash,
    disk_fsync_file_def: Hash,
    disk_fsync_file_unfold: Hash,
    disk_close_fd_def: Hash,
    disk_close_fd_unfold: Hash,
    disk_rename_def: Hash,
    disk_rename_unfold: Hash,
    disk_fsync_dir_def: Hash,
    disk_fsync_dir_unfold: Hash,
    disk_log_fault_def: Hash,
    disk_log_fault_unfold: Hash,
    spontaneous_flush_rel_def: Hash,
    spontaneous_flush_rel_unfold: Hash,
    crash_step_def: Hash,
    crash_step_unfold: Hash,
    posix_disk_handler_def: Hash,
    posix_disk_handler_unfold: Hash,
    fsync_file_preserves_dirty_dirs: Hash,
    fsync_file_preserves_durable_dir: Hash,
    fsync_file_clears_inode_dirty: Hash,
    fsync_dir_preserves_dirty_writes: Hash,
    fsync_dir_preserves_durable_inodes: Hash,
    crash_step_honest_preserves_clean_inode: Hash,
    crash_step_honest_preserves_clean_dir: Hash,
}

fn admit_transitions(
    core: &mut Core,
    bv: &BvTheoryHashes,
    lc: &ListCombHashes,
    ct: &CoreTypesHashes,
) -> Result<TransitionsHashes, CombError> {
    let pc = &bv.pc;
    let na = &pc.na;
    let nl = &na.nl;
    let l = &nl.logic;

    // 1. INODE_MAP_SET m w
    let inode_map_set_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let s4k = ty_sector4k(a);
        let ls4k = ty_list(a, s4k);
        let imap = ty_inode_map(a);
        let p_ns = ty_pair(a, nat, s4k);
        let dw = ty_dirty_write(a);
        let vm = a.mk_fvar(0, imap);
        let vw = a.mk_fvar(1, dw);
        let vj = a.mk_fvar(2, nat);
        let w_ino = mk_fst(a, nat, p_ns, vw);
        let w_rest = mk_snd(a, nat, p_ns, vw);
        let w_sec = mk_fst(a, nat, s4k, w_rest);
        let w_val = mk_snd(a, nat, s4k, w_rest);
        let mj = a.mk_app(vm, vj);
        let updated = mk_list_set_at(a, s4k, mk_sector4k_zero(a), w_sec, w_val, mj);
        let eq = a.mk_eq_typed(nat, vj, w_ino);
        let body = mk_lam(a, 2, nat, mk_c_cond(a, ls4k, eq, updated, mj));
        Ok(mk_lam_many(a, &[(0, imap), (1, dw)], body))
    };
    let inode_map_set_def = admit_def_const_safe(
        core,
        C_INODE_MAP_SET,
        0,
        register_posix_disk_sigs,
        inode_map_set_rhs,
    )?;
    let inode_map_set_unfold = admit_unfold_safe(
        core,
        C_INODE_MAP_SET,
        0,
        inode_map_set_def,
        |a| vec![ty_inode_map(a), ty_dirty_write(a)],
        register_posix_disk_sigs,
        inode_map_set_rhs,
    )?;

    // 2. INODE_MAP_TEAR sched m w
    let inode_map_tear_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let s4k = ty_sector4k(a);
        let ls4k = ty_list(a, s4k);
        let imap = ty_inode_map(a);
        let sc = ty_crash_sched(a);
        let p_ns = ty_pair(a, nat, s4k);
        let dw = ty_dirty_write(a);
        let vs = a.mk_fvar(0, sc);
        let vm = a.mk_fvar(1, imap);
        let vw = a.mk_fvar(2, dw);
        let vj = a.mk_fvar(3, nat);
        let w_ino = mk_fst(a, nat, p_ns, vw);
        let w_rest = mk_snd(a, nat, p_ns, vw);
        let w_sec = mk_fst(a, nat, s4k, w_rest);
        let w_val = mk_snd(a, nat, s4k, w_rest);
        let mj = a.mk_app(vm, vj);
        let z4k = mk_sector4k_zero(a);
        let old_sec = mk_list_nth_or(a, s4k, z4k, w_sec, mj);
        let mask = mk_app2(a, mk_sched_sub_mask(a, vs), w_ino, w_sec);
        let tidx = mk_app2(a, mk_sched_tear_idx(a, vs), w_ino, w_sec);
        let cut = mk_app2(a, mk_sched_byte_cut(a, vs), w_ino, w_sec);
        let torn = mk_tear_sector4k(a, old_sec, w_val, mask, tidx, cut);
        let updated = mk_list_set_at(a, s4k, z4k, w_sec, torn, mj);
        let eq = a.mk_eq_typed(nat, vj, w_ino);
        let body = mk_lam(a, 3, nat, mk_c_cond(a, ls4k, eq, updated, mj));
        Ok(mk_lam_many(a, &[(0, sc), (1, imap), (2, dw)], body))
    };
    let inode_map_tear_def = admit_def_const_safe(
        core,
        C_INODE_MAP_TEAR,
        0,
        register_posix_disk_sigs,
        inode_map_tear_rhs,
    )?;
    let inode_map_tear_unfold = admit_unfold_safe(
        core,
        C_INODE_MAP_TEAR,
        0,
        inode_map_tear_def,
        |a| vec![ty_crash_sched(a), ty_inode_map(a), ty_dirty_write(a)],
        register_posix_disk_sigs,
        inode_map_tear_rhs,
    )?;

    // 3. APPLY_WRITE_LIST m ws := LIST_FOLD (λm0. m0) (λw rec m0. rec (INODE_MAP_SET m0 w)) ws m
    let apply_wl_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let imap = ty_inode_map(a);
        let dw = ty_dirty_write(a);
        let dwl = ty_list(a, dw);
        let mm = a.ty_fun(imap, imap);
        let vm = a.mk_fvar(0, imap);
        let vws = a.mk_fvar(1, dwl);
        let vw = a.mk_fvar(2, dw);
        let vrec = a.mk_fvar(3, mm);
        let vm0 = a.mk_fvar(4, imap);
        let base = mk_lam(a, 4, imap, vm0);
        let step = mk_lam_many(
            a,
            &[(2, dw), (3, mm), (4, imap)],
            a.mk_app(vrec, mk_inode_map_set(a, vm0, vw)),
        );
        let fld = mk_list_fold(a, dw, mm, base, step, vws);
        Ok(mk_lam_many(a, &[(0, imap), (1, dwl)], a.mk_app(fld, vm)))
    };
    let apply_write_list_def = admit_def_const_safe(
        core,
        C_APPLY_WRITE_LIST,
        0,
        register_posix_disk_sigs,
        apply_wl_rhs,
    )?;
    let apply_write_list_unfold = admit_unfold_safe(
        core,
        C_APPLY_WRITE_LIST,
        0,
        apply_write_list_def,
        |a| vec![ty_inode_map(a), ty_list(a, ty_dirty_write(a))],
        register_posix_disk_sigs,
        apply_wl_rhs,
    )?;

    let apply_write_list_nil = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let imap = ty_inode_map(cp.arena_mut());
        let dw = ty_dirty_write(cp.arena_mut());
        let dwl = ty_list(cp.arena_mut(), dw);
        let mm = cp.arena_mut().ty_fun(imap, imap);
        let vm = cp.arena_mut().mk_fvar(0, imap);
        let vws = cp.arena_mut().mk_fvar(1, dwl);
        let vw = cp.arena_mut().mk_fvar(2, dw);
        let vrec = cp.arena_mut().mk_fvar(3, mm);
        let vm0 = cp.arena_mut().mk_fvar(4, imap);
        let base = mk_lam(cp.arena_mut(), 4, imap, vm0);
        let step = mk_lam_many(
            cp.arena_mut(),
            &[(2, dw), (3, mm), (4, imap)],
            cp.arena_mut().mk_app(vrec, mk_inode_map_set(cp.arena_mut(), vm0, vw)),
        );
        let nil_dw = mk_nil(cp.arena_mut(), dw);
        let unf_s = {
            let lhs = mk_apply_write_list(cp.arena_mut(), vm, vws);
            let fld = mk_list_fold(cp.arena_mut(), dw, mm, base, step, vws);
            let rhs = cp.arena_mut().mk_app(fld, vm);
            cp.arena_mut().mk_eq_typed(imap, lhs, rhs)
        };
        let u = cp.use_lemma(apply_write_list_unfold, unf_s, vec![], vec![(1, dwl, nil_dw)])?;
        let fnil = cp_list_fold_nil(cp, nl, dw, mm, base, step)?;
        let rm = cp.refl(vm)?;
        let s1 = cp.mk_comb(fnil, rm)?;
        let s2 = cp.beta(base, vm)?;
        cp.trans_chain(&[u, s1, s2])
    })?;

    let apply_write_list_cons = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let imap = ty_inode_map(cp.arena_mut());
        let dw = ty_dirty_write(cp.arena_mut());
        let dwl = ty_list(cp.arena_mut(), dw);
        let mm = cp.arena_mut().ty_fun(imap, imap);
        let vm = cp.arena_mut().mk_fvar(0, imap);
        let vws = cp.arena_mut().mk_fvar(1, dwl);
        let ve = cp.arena_mut().mk_fvar(2, dw);
        let vt = cp.arena_mut().mk_fvar(3, dwl);
        let vw = cp.arena_mut().mk_fvar(4, dw);
        let vrec = cp.arena_mut().mk_fvar(5, mm);
        let vm0 = cp.arena_mut().mk_fvar(6, imap);
        let base = mk_lam(cp.arena_mut(), 6, imap, vm0);
        let step = mk_lam_many(
            cp.arena_mut(),
            &[(4, dw), (5, mm), (6, imap)],
            cp.arena_mut().mk_app(vrec, mk_inode_map_set(cp.arena_mut(), vm0, vw)),
        );
        let cet = mk_cons(cp.arena_mut(), dw, ve, vt);
        let unf_s = {
            let lhs = mk_apply_write_list(cp.arena_mut(), vm, vws);
            let fld = mk_list_fold(cp.arena_mut(), dw, mm, base, step, vws);
            let rhs = cp.arena_mut().mk_app(fld, vm);
            cp.arena_mut().mk_eq_typed(imap, lhs, rhs)
        };
        let u1 = cp.use_lemma(apply_write_list_unfold, unf_s, vec![], vec![(1, dwl, cet)])?;
        let fc = cp_list_fold_cons(cp, nl, dw, mm, base, step, ve, vt)?;
        let rm = cp.refl(vm)?;
        let s1 = cp.mk_comb(fc, rm)?;
        let fld_t = mk_list_fold(cp.arena_mut(), dw, mm, base, step, vt);
        let br = cp.beta_reduce_n(step, &[ve, fld_t, vm])?;
        let m_next = mk_inode_map_set(cp.arena_mut(), vm, ve);
        let u2 = cp.use_lemma(
            apply_write_list_unfold,
            unf_s,
            vec![],
            vec![(0, imap, m_next), (1, dwl, vt)],
        )?;
        let u2_s = cp.sym(u2)?;
        cp.trans_chain(&[u1, s1, br, u2_s])
    })?;

    // (∀w. LIST_MEM w ws ==> ¬(FST w = j)) ==> APPLY_WRITE_LIST m ws j = m j
    let apply_write_list_preserves_other = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let s4k = ty_sector4k(cp.arena_mut());
        let ls4k = ty_list(cp.arena_mut(), s4k);
        let p_ns = ty_pair(cp.arena_mut(), nat, s4k);
        let imap = ty_inode_map(cp.arena_mut());
        let dw = ty_dirty_write(cp.arena_mut());
        let dwl = ty_list(cp.arena_mut(), dw);
        let vws = cp.arena_mut().mk_fvar(0, dwl);
        let vm = cp.arena_mut().mk_fvar(1, imap);
        let vj = cp.arena_mut().mk_fvar(2, nat);
        let vw = cp.arena_mut().mk_fvar(3, dw);
        let vh = cp.arena_mut().mk_fvar(4, dw);
        let vt = cp.arena_mut().mk_fvar(5, dwl);

        let mk_hyp = |a: &mut HolArena, xs: TermId| -> TermId {
            let mem = mk_list_mem(a, dw, vw, xs);
            let neq = mk_c_not(a, a.mk_eq_typed(nat, mk_fst(a, nat, p_ns, vw), vj));
            mk_c_forall(a, 3, dw, mk_c_imp(a, mem, neq))
        };
        let pbody = {
            let hyp = mk_hyp(cp.arena_mut(), vws);
            let lhs = cp.arena_mut().mk_app(mk_apply_write_list(cp.arena_mut(), vm, vws), vj);
            let rhs = cp.arena_mut().mk_app(vm, vj);
            let eq = cp.arena_mut().mk_eq_typed(ls4k, lhs, rhs);
            mk_c_forall(cp.arena_mut(), 1, imap, mk_c_imp(cp.arena_mut(), hyp, eq))
        };
        let pred = mk_lam(cp.arena_mut(), 0, dwl, pbody);

        let base = {
            let nil_dw = mk_nil(cp.arena_mut(), dw);
            let hyp = mk_hyp(cp.arena_mut(), nil_dw);
            let aw_n_s = {
                let zm = cp.arena_mut().mk_fvar(0, imap);
                cp.arena_mut().mk_eq_typed(imap, mk_apply_write_list(cp.arena_mut(), zm, nil_dw), zm)
            };
            let an = cp.use_lemma(apply_write_list_nil, aw_n_s, vec![], vec![(0, imap, vm)])?;
            let rj = cp.refl(vj)?;
            let eq = cp.mk_comb(an, rj)?;
            let imp = cp.disch(l, hyp, eq)?;
            cp.forall_intro(l, 1, imap, imp)?
        };
        let step = {
            let cht = mk_cons(cp.arena_mut(), dw, vh, vt);
            let ih_tm = {
                let hyp = mk_hyp(cp.arena_mut(), vt);
                let lhs = cp.arena_mut().mk_app(mk_apply_write_list(cp.arena_mut(), vm, vt), vj);
                let rhs = cp.arena_mut().mk_app(vm, vj);
                let eq = cp.arena_mut().mk_eq_typed(ls4k, lhs, rhs);
                mk_c_forall(cp.arena_mut(), 1, imap, mk_c_imp(cp.arena_mut(), hyp, eq))
            };
            let ih = cp.assume(ih_tm);
            let hyp_c = mk_hyp(cp.arena_mut(), cht);
            let hc = cp.assume(hyp_c);

            // Prove ¬(FST vh = vj) using list_mem_here
            let mem_here_s = {
                let tv0 = cp.arena_mut().ty_var(0);
                let l0 = ty_list(cp.arena_mut(), tv0);
                let zx = cp.arena_mut().mk_fvar(0, tv0);
                let zt = cp.arena_mut().mk_fvar(3, l0);
                mk_list_mem(cp.arena_mut(), tv0, zx, mk_cons(cp.arena_mut(), tv0, zx, zt))
            };
            let mh = cp.use_lemma(
                lc.list_mem_here,
                mem_here_s,
                vec![(0, dw)],
                vec![(0, dw, vh), (3, dwl, vt)],
            )?;
            let h_vh = cp.forall_elim(l, hc, vh)?;
            let neq_hj = cp.mp(l, h_vh, mh)?; // ¬(FST vh = vj)
            let neq_jh = cp_neq_sym(cp, l, nat, mk_fst(cp.arena_mut(), nat, p_ns, vh), vj, neq_hj)?;

            // Prove hyp(vt) using list_mem_there
            let hyp_t = {
                let mt = mk_list_mem(cp.arena_mut(), dw, vw, vt);
                let h_mt = cp.assume(mt);
                let mem_there_s = {
                    let tv0 = cp.arena_mut().ty_var(0);
                    let l0 = ty_list(cp.arena_mut(), tv0);
                    let zx = cp.arena_mut().mk_fvar(0, tv0);
                    let ze = cp.arena_mut().mk_fvar(2, tv0);
                    let zt = cp.arena_mut().mk_fvar(3, l0);
                    mk_c_imp(
                        cp.arena_mut(),
                        mk_list_mem(cp.arena_mut(), tv0, zx, zt),
                        mk_list_mem(cp.arena_mut(), tv0, zx, mk_cons(cp.arena_mut(), tv0, ze, zt)),
                    )
                };
                let mth = cp.use_lemma(
                    lc.list_mem_there,
                    mem_there_s,
                    vec![(0, dw)],
                    vec![(0, dw, vw), (2, dw, vh), (3, dwl, vt)],
                )?;
                let m_cht = cp.mp(l, mth, h_mt)?;
                let h_vw = cp.forall_elim(l, hc, vw)?;
                let neq_wj = cp.mp(l, h_vw, m_cht)?;
                let imp = cp.disch(l, mt, neq_wj)?;
                cp.forall_intro(l, 3, dw, imp)?
            };

            let m_next = mk_inode_map_set(cp.arena_mut(), vm, vh);
            let ih_next = cp.forall_elim(l, ih, m_next)?;
            let eq_tail = cp.mp(l, ih_next, hyp_t)?; // apply_write_list m_next vt j = m_next j

            // apply_write_list m (vh :: vt) j = apply_write_list m_next vt j
            let awc_s = {
                let zm = cp.arena_mut().mk_fvar(0, imap);
                let ze = cp.arena_mut().mk_fvar(2, dw);
                let zt = cp.arena_mut().mk_fvar(3, dwl);
                let lhs = mk_apply_write_list(cp.arena_mut(), zm, mk_cons(cp.arena_mut(), dw, ze, zt));
                let rhs = mk_apply_write_list(cp.arena_mut(), mk_inode_map_set(cp.arena_mut(), zm, ze), zt);
                cp.arena_mut().mk_eq_typed(imap, lhs, rhs)
            };
            let awc = cp.use_lemma(
                apply_write_list_cons,
                awc_s,
                vec![],
                vec![(0, imap, vm), (2, dw, vh), (3, dwl, vt)],
            )?;
            let rj = cp.refl(vj)?;
            let s1 = cp.mk_comb(awc, rj)?;

            // m_next j = m j (via inode_map_set_unfold + cond_of_false)
            let ims_s = {
                let zm = cp.arena_mut().mk_fvar(0, imap);
                let zw = cp.arena_mut().mk_fvar(1, dw);
                let zj = cp.arena_mut().mk_fvar(2, nat);
                let w_ino = mk_fst(cp.arena_mut(), nat, p_ns, zw);
                let w_rest = mk_snd(cp.arena_mut(), nat, p_ns, zw);
                let w_sec = mk_fst(cp.arena_mut(), nat, s4k, w_rest);
                let w_val = mk_snd(cp.arena_mut(), nat, s4k, w_rest);
                let mj = cp.arena_mut().mk_app(zm, zj);
                let upd = mk_list_set_at(cp.arena_mut(), s4k, mk_sector4k_zero(cp.arena_mut()), w_sec, w_val, mj);
                let eq = cp.arena_mut().mk_eq_typed(nat, zj, w_ino);
                let rhs = mk_lam(cp.arena_mut(), 2, nat, mk_c_cond(cp.arena_mut(), ls4k, eq, upd, mj));
                cp.arena_mut().mk_eq_typed(imap, mk_inode_map_set(cp.arena_mut(), zm, zw), rhs)
            };
            let ims = cp.use_lemma(
                inode_map_set_unfold,
                ims_s,
                vec![],
                vec![(0, imap, vm), (1, dw, vh)],
            )?;
            let s2 = cp.mk_comb(ims, rj)?;
            let (_, _, s2_rhs) = cp.arena().dest_eq(s2.concl)?;
            let (abs_tm, _) = crate::logic::dest_app(cp.arena(), s2_rhs)?;
            let s3 = cp.beta(abs_tm, vj)?;
            let h_rest = mk_snd(cp.arena_mut(), nat, p_ns, vh);
            let h_sec = mk_fst(cp.arena_mut(), nat, s4k, h_rest);
            let h_val = mk_snd(cp.arena_mut(), nat, s4k, h_rest);
            let mj = cp.arena_mut().mk_app(vm, vj);
            let upd = mk_list_set_at(cp.arena_mut(), s4k, mk_sector4k_zero(cp.arena_mut()), h_sec, h_val, mj);
            let s4 = cp_cond_of_false(cp, l, ls4k, neq_jh, upd, mj)?;
            let eq = cp.trans_chain(&[s1, eq_tail, s2, s3, s4])?;
            let imp1 = cp.disch(l, hyp_c, eq)?;
            let all_m = cp.forall_intro(l, 1, imap, imp1)?;
            let imp = cp.disch(l, ih_tm, all_m)?;
            cp.forall_intro_many(l, &[(4, dw), (5, dwl)], imp)?
        };
        let all = cp.list_ind(nl, dw, pred, base, step)?;
        let e1 = cp.forall_elim(l, all, vws)?;
        cp.forall_elim(l, e1, vm)
    })?;

    // 4. APPLY_CRASH_WRITES sched m ws
    let apply_cw_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let sc = ty_crash_sched(a);
        let imap = ty_inode_map(a);
        let dw = ty_dirty_write(a);
        let dwl = ty_list(a, dw);
        let mm = a.ty_fun(imap, imap);
        let vs = a.mk_fvar(0, sc);
        let vm = a.mk_fvar(1, imap);
        let vws = a.mk_fvar(2, dwl);
        let vw = a.mk_fvar(3, dw);
        let vrec = a.mk_fvar(4, mm);
        let vm0 = a.mk_fvar(5, imap);
        let base = mk_lam(a, 5, imap, vm0);
        let step = mk_lam_many(
            a,
            &[(3, dw), (4, mm), (5, imap)],
            a.mk_app(vrec, mk_inode_map_tear(a, vs, vm0, vw)),
        );
        let fld = mk_list_fold(a, dw, mm, base, step, vws);
        Ok(mk_lam_many(a, &[(0, sc), (1, imap), (2, dwl)], a.mk_app(fld, vm)))
    };
    let apply_crash_writes_def = admit_def_const_safe(
        core,
        C_APPLY_CRASH_WRITES,
        0,
        register_posix_disk_sigs,
        apply_cw_rhs,
    )?;
    let apply_crash_writes_unfold = admit_unfold_safe(
        core,
        C_APPLY_CRASH_WRITES,
        0,
        apply_crash_writes_def,
        |a| vec![ty_crash_sched(a), ty_inode_map(a), ty_list(a, ty_dirty_write(a))],
        register_posix_disk_sigs,
        apply_cw_rhs,
    )?;

    let apply_crash_writes_nil = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let sc = ty_crash_sched(cp.arena_mut());
        let imap = ty_inode_map(cp.arena_mut());
        let dw = ty_dirty_write(cp.arena_mut());
        let dwl = ty_list(cp.arena_mut(), dw);
        let mm = cp.arena_mut().ty_fun(imap, imap);
        let vs = cp.arena_mut().mk_fvar(0, sc);
        let vm = cp.arena_mut().mk_fvar(1, imap);
        let vws = cp.arena_mut().mk_fvar(2, dwl);
        let vw = cp.arena_mut().mk_fvar(3, dw);
        let vrec = cp.arena_mut().mk_fvar(4, mm);
        let vm0 = cp.arena_mut().mk_fvar(5, imap);
        let base = mk_lam(cp.arena_mut(), 5, imap, vm0);
        let step = mk_lam_many(
            cp.arena_mut(),
            &[(3, dw), (4, mm), (5, imap)],
            cp.arena_mut().mk_app(vrec, mk_inode_map_tear(cp.arena_mut(), vs, vm0, vw)),
        );
        let nil_dw = mk_nil(cp.arena_mut(), dw);
        let unf_s = {
            let lhs = mk_apply_crash_writes(cp.arena_mut(), vs, vm, vws);
            let fld = mk_list_fold(cp.arena_mut(), dw, mm, base, step, vws);
            let rhs = cp.arena_mut().mk_app(fld, vm);
            cp.arena_mut().mk_eq_typed(imap, lhs, rhs)
        };
        let u = cp.use_lemma(apply_crash_writes_unfold, unf_s, vec![], vec![(2, dwl, nil_dw)])?;
        let fnil = cp_list_fold_nil(cp, nl, dw, mm, base, step)?;
        let rm = cp.refl(vm)?;
        let s1 = cp.mk_comb(fnil, rm)?;
        let s2 = cp.beta(base, vm)?;
        cp.trans_chain(&[u, s1, s2])
    })?;

    let apply_crash_writes_cons = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let sc = ty_crash_sched(cp.arena_mut());
        let imap = ty_inode_map(cp.arena_mut());
        let dw = ty_dirty_write(cp.arena_mut());
        let dwl = ty_list(cp.arena_mut(), dw);
        let mm = cp.arena_mut().ty_fun(imap, imap);
        let vs = cp.arena_mut().mk_fvar(0, sc);
        let vm = cp.arena_mut().mk_fvar(1, imap);
        let vws = cp.arena_mut().mk_fvar(2, dwl);
        let ve = cp.arena_mut().mk_fvar(3, dw);
        let vt = cp.arena_mut().mk_fvar(4, dwl);
        let vw = cp.arena_mut().mk_fvar(5, dw);
        let vrec = cp.arena_mut().mk_fvar(6, mm);
        let vm0 = cp.arena_mut().mk_fvar(7, imap);
        let base = mk_lam(cp.arena_mut(), 7, imap, vm0);
        let step = mk_lam_many(
            cp.arena_mut(),
            &[(5, dw), (6, mm), (7, imap)],
            cp.arena_mut().mk_app(vrec, mk_inode_map_tear(cp.arena_mut(), vs, vm0, vw)),
        );
        let cet = mk_cons(cp.arena_mut(), dw, ve, vt);
        let unf_s = {
            let lhs = mk_apply_crash_writes(cp.arena_mut(), vs, vm, vws);
            let fld = mk_list_fold(cp.arena_mut(), dw, mm, base, step, vws);
            let rhs = cp.arena_mut().mk_app(fld, vm);
            cp.arena_mut().mk_eq_typed(imap, lhs, rhs)
        };
        let u1 = cp.use_lemma(apply_crash_writes_unfold, unf_s, vec![], vec![(2, dwl, cet)])?;
        let fc = cp_list_fold_cons(cp, nl, dw, mm, base, step, ve, vt)?;
        let rm = cp.refl(vm)?;
        let s1 = cp.mk_comb(fc, rm)?;
        let fld_t = mk_list_fold(cp.arena_mut(), dw, mm, base, step, vt);
        let br = cp.beta_reduce_n(step, &[ve, fld_t, vm])?;
        let m_next = mk_inode_map_tear(cp.arena_mut(), vs, vm, ve);
        let u2 = cp.use_lemma(
            apply_crash_writes_unfold,
            unf_s,
            vec![],
            vec![(1, imap, m_next), (2, dwl, vt)],
        )?;
        let u2_s = cp.sym(u2)?;
        cp.trans_chain(&[u1, s1, br, u2_s])
    })?;

    // (∀w. LIST_MEM w ws ==> ¬(FST w = j)) ==> APPLY_CRASH_WRITES sched m ws j = m j
    let apply_crash_writes_preserves_other =
        admit_factored_thm(core, register_posix_disk_sigs, |cp| {
            let nat = ty_nat(cp.arena_mut());
            let s4k = ty_sector4k(cp.arena_mut());
            let ls4k = ty_list(cp.arena_mut(), s4k);
            let p_ns = ty_pair(cp.arena_mut(), nat, s4k);
            let sc = ty_crash_sched(cp.arena_mut());
            let imap = ty_inode_map(cp.arena_mut());
            let dw = ty_dirty_write(cp.arena_mut());
            let dwl = ty_list(cp.arena_mut(), dw);
            let vws = cp.arena_mut().mk_fvar(0, dwl);
            let vs = cp.arena_mut().mk_fvar(1, sc);
            let vm = cp.arena_mut().mk_fvar(2, imap);
            let vj = cp.arena_mut().mk_fvar(3, nat);
            let vw = cp.arena_mut().mk_fvar(4, dw);
            let vh = cp.arena_mut().mk_fvar(5, dw);
            let vt = cp.arena_mut().mk_fvar(6, dwl);

            let mk_hyp = |a: &mut HolArena, xs: TermId| -> TermId {
                let mem = mk_list_mem(a, dw, vw, xs);
                let neq = mk_c_not(a, a.mk_eq_typed(nat, mk_fst(a, nat, p_ns, vw), vj));
                mk_c_forall(a, 4, dw, mk_c_imp(a, mem, neq))
            };
            let pbody = {
                let hyp = mk_hyp(cp.arena_mut(), vws);
                let lhs = cp.arena_mut().mk_app(mk_apply_crash_writes(cp.arena_mut(), vs, vm, vws), vj);
                let rhs = cp.arena_mut().mk_app(vm, vj);
                let eq = cp.arena_mut().mk_eq_typed(ls4k, lhs, rhs);
                mk_c_forall(cp.arena_mut(), 2, imap, mk_c_imp(cp.arena_mut(), hyp, eq))
            };
            let pred = mk_lam(cp.arena_mut(), 0, dwl, pbody);

            let base = {
                let nil_dw = mk_nil(cp.arena_mut(), dw);
                let hyp = mk_hyp(cp.arena_mut(), nil_dw);
                let acn_s = {
                    let zs = cp.arena_mut().mk_fvar(0, sc);
                    let zm = cp.arena_mut().mk_fvar(1, imap);
                    cp.arena_mut().mk_eq_typed(imap, mk_apply_crash_writes(cp.arena_mut(), zs, zm, nil_dw), zm)
                };
                let an = cp.use_lemma(
                    apply_crash_writes_nil,
                    acn_s,
                    vec![],
                    vec![(0, sc, vs), (1, imap, vm)],
                )?;
                let rj = cp.refl(vj)?;
                let eq = cp.mk_comb(an, rj)?;
                let imp = cp.disch(l, hyp, eq)?;
                cp.forall_intro(l, 2, imap, imp)?
            };
            let step = {
                let cht = mk_cons(cp.arena_mut(), dw, vh, vt);
                let ih_tm = {
                    let hyp = mk_hyp(cp.arena_mut(), vt);
                    let lhs = cp.arena_mut().mk_app(mk_apply_crash_writes(cp.arena_mut(), vs, vm, vt), vj);
                    let rhs = cp.arena_mut().mk_app(vm, vj);
                    let eq = cp.arena_mut().mk_eq_typed(ls4k, lhs, rhs);
                    mk_c_forall(cp.arena_mut(), 2, imap, mk_c_imp(cp.arena_mut(), hyp, eq))
                };
                let ih = cp.assume(ih_tm);
                let hyp_c = mk_hyp(cp.arena_mut(), cht);
                let hc = cp.assume(hyp_c);

                let mem_here_s = {
                    let tv0 = cp.arena_mut().ty_var(0);
                    let l0 = ty_list(cp.arena_mut(), tv0);
                    let zx = cp.arena_mut().mk_fvar(0, tv0);
                    let zt = cp.arena_mut().mk_fvar(3, l0);
                    mk_list_mem(cp.arena_mut(), tv0, zx, mk_cons(cp.arena_mut(), tv0, zx, zt))
                };
                let mh = cp.use_lemma(
                    lc.list_mem_here,
                    mem_here_s,
                    vec![(0, dw)],
                    vec![(0, dw, vh), (3, dwl, vt)],
                )?;
                let h_vh = cp.forall_elim(l, hc, vh)?;
                let neq_hj = cp.mp(l, h_vh, mh)?;
                let neq_jh = cp_neq_sym(cp, l, nat, mk_fst(cp.arena_mut(), nat, p_ns, vh), vj, neq_hj)?;

                let hyp_t = {
                    let mt = mk_list_mem(cp.arena_mut(), dw, vw, vt);
                    let h_mt = cp.assume(mt);
                    let mem_there_s = {
                        let tv0 = cp.arena_mut().ty_var(0);
                        let l0 = ty_list(cp.arena_mut(), tv0);
                        let zx = cp.arena_mut().mk_fvar(0, tv0);
                        let ze = cp.arena_mut().mk_fvar(2, tv0);
                        let zt = cp.arena_mut().mk_fvar(3, l0);
                        mk_c_imp(
                            cp.arena_mut(),
                            mk_list_mem(cp.arena_mut(), tv0, zx, zt),
                            mk_list_mem(cp.arena_mut(), tv0, zx, mk_cons(cp.arena_mut(), tv0, ze, zt)),
                        )
                    };
                    let mth = cp.use_lemma(
                        lc.list_mem_there,
                        mem_there_s,
                        vec![(0, dw)],
                        vec![(0, dw, vw), (2, dw, vh), (3, dwl, vt)],
                    )?;
                    let m_cht = cp.mp(l, mth, h_mt)?;
                    let h_vw = cp.forall_elim(l, hc, vw)?;
                    let neq_wj = cp.mp(l, h_vw, m_cht)?;
                    let imp = cp.disch(l, mt, neq_wj)?;
                    cp.forall_intro(l, 4, dw, imp)?
                };

                let m_next = mk_inode_map_tear(cp.arena_mut(), vs, vm, vh);
                let ih_next = cp.forall_elim(l, ih, m_next)?;
                let eq_tail = cp.mp(l, ih_next, hyp_t)?;

                let acc_s = {
                    let zs = cp.arena_mut().mk_fvar(0, sc);
                    let zm = cp.arena_mut().mk_fvar(1, imap);
                    let ze = cp.arena_mut().mk_fvar(3, dw);
                    let zt = cp.arena_mut().mk_fvar(4, dwl);
                    let lhs = mk_apply_crash_writes(cp.arena_mut(), zs, zm, mk_cons(cp.arena_mut(), dw, ze, zt));
                    let rhs = mk_apply_crash_writes(cp.arena_mut(), zs, mk_inode_map_tear(cp.arena_mut(), zs, zm, ze), zt);
                    cp.arena_mut().mk_eq_typed(imap, lhs, rhs)
                };
                let acc = cp.use_lemma(
                    apply_crash_writes_cons,
                    acc_s,
                    vec![],
                    vec![(0, sc, vs), (1, imap, vm), (3, dw, vh), (4, dwl, vt)],
                )?;
                let rj = cp.refl(vj)?;
                let s1 = cp.mk_comb(acc, rj)?;

                let imt_s = {
                    let zs = cp.arena_mut().mk_fvar(0, sc);
                    let zm = cp.arena_mut().mk_fvar(1, imap);
                    let zw = cp.arena_mut().mk_fvar(2, dw);
                    let zj = cp.arena_mut().mk_fvar(3, nat);
                    let w_ino = mk_fst(cp.arena_mut(), nat, p_ns, zw);
                    let w_rest = mk_snd(cp.arena_mut(), nat, p_ns, zw);
                    let w_sec = mk_fst(cp.arena_mut(), nat, s4k, w_rest);
                    let w_val = mk_snd(cp.arena_mut(), nat, s4k, w_rest);
                    let mj = cp.arena_mut().mk_app(zm, zj);
                    let z4k = mk_sector4k_zero(cp.arena_mut());
                    let old_sec = mk_list_nth_or(cp.arena_mut(), s4k, z4k, w_sec, mj);
                    let mask = mk_app2(cp.arena_mut(), mk_sched_sub_mask(cp.arena_mut(), zs), w_ino, w_sec);
                    let tidx = mk_app2(cp.arena_mut(), mk_sched_tear_idx(cp.arena_mut(), zs), w_ino, w_sec);
                    let cut = mk_app2(cp.arena_mut(), mk_sched_byte_cut(cp.arena_mut(), zs), w_ino, w_sec);
                    let torn = mk_tear_sector4k(cp.arena_mut(), old_sec, w_val, mask, tidx, cut);
                    let upd = mk_list_set_at(cp.arena_mut(), s4k, z4k, w_sec, torn, mj);
                    let eq = cp.arena_mut().mk_eq_typed(nat, zj, w_ino);
                    let rhs = mk_lam(cp.arena_mut(), 3, nat, mk_c_cond(cp.arena_mut(), ls4k, eq, upd, mj));
                    cp.arena_mut().mk_eq_typed(imap, mk_inode_map_tear(cp.arena_mut(), zs, zm, zw), rhs)
                };
                let imt = cp.use_lemma(
                    inode_map_tear_unfold,
                    imt_s,
                    vec![],
                    vec![(0, sc, vs), (1, imap, vm), (2, dw, vh)],
                )?;
                let s2 = cp.mk_comb(imt, rj)?;
                let (_, _, s2_rhs) = cp.arena().dest_eq(s2.concl)?;
                let (abs_tm, _) = crate::logic::dest_app(cp.arena(), s2_rhs)?;
                let s3 = cp.beta(abs_tm, vj)?;
                let (_, _, s3_rhs) = cp.arena().dest_eq(s3.concl)?;
                // s3_rhs = COND (vj = FST vh) upd (vm vj)
                let (c_app, else_tm) = crate::logic::dest_app(cp.arena(), s3_rhs)?;
                let (_, then_tm) = crate::logic::dest_app(cp.arena(), c_app)?;
                let s4 = cp_cond_of_false(cp, l, ls4k, neq_jh, then_tm, else_tm)?;
                let eq = cp.trans_chain(&[s1, eq_tail, s2, s3, s4])?;
                let imp1 = cp.disch(l, hyp_c, eq)?;
                let all_m = cp.forall_intro(l, 2, imap, imp1)?;
                let imp = cp.disch(l, ih_tm, all_m)?;
                cp.forall_intro_many(l, &[(5, dw), (6, dwl)], imp)?
            };
            let all = cp.list_ind(nl, dw, pred, base, step)?;
            let e1 = cp.forall_elim(l, all, vws)?;
            cp.forall_elim(l, e1, vm)
        })?;

    // 5. APPLY_LYING_CORRUPT sched m
    let apply_lc_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let s4k = ty_sector4k(a);
        let os4k = ty_option(a, s4k);
        let ls4k = ty_list(a, s4k);
        let sc = ty_crash_sched(a);
        let imap = ty_inode_map(a);
        let vs = a.mk_fvar(0, sc);
        let vm = a.mk_fvar(1, imap);
        let vino = a.mk_fvar(2, nat);
        let vk = a.mk_fvar(3, nat);
        let vbad = a.mk_fvar(4, s4k);
        let lc_k = mk_app2(a, mk_sched_lying_corrupt(a, vs), vino, vk);
        let all_none = mk_c_forall(a, 3, nat, a.mk_eq_typed(os4k, lc_k, mk_none(a, s4k)));
        let m_ino = a.mk_app(vm, vino);
        let nz = mk_nat_zero(a);
        let len_m = mk_list_len(a, s4k, m_ino);
        let orig_k = mk_list_nth_or(a, s4k, mk_sector4k_zero(a), vk, m_ino);
        let on_some = mk_lam(a, 4, s4k, vbad);
        let cell_fn = mk_lam(a, 3, nat, mk_opt_case(a, s4k, s4k, lc_k, orig_k, on_some));
        let corrupted = mk_tabulate_from(a, s4k, nz, len_m, cell_fn);
        let body = mk_lam(a, 2, nat, mk_c_cond(a, ls4k, all_none, m_ino, corrupted));
        Ok(mk_lam_many(a, &[(0, sc), (1, imap)], body))
    };
    let apply_lying_corrupt_def = admit_def_const_safe(
        core,
        C_APPLY_LYING_CORRUPT,
        0,
        register_posix_disk_sigs,
        apply_lc_rhs,
    )?;
    let apply_lying_corrupt_unfold = admit_unfold_safe(
        core,
        C_APPLY_LYING_CORRUPT,
        0,
        apply_lying_corrupt_def,
        |a| vec![ty_crash_sched(a), ty_inode_map(a)],
        register_posix_disk_sigs,
        apply_lc_rhs,
    )?;

    let apply_lying_corrupt_honest = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let s4k = ty_sector4k(cp.arena_mut());
        let os4k = ty_option(cp.arena_mut(), s4k);
        let ls4k = ty_list(cp.arena_mut(), s4k);
        let sc = ty_crash_sched(cp.arena_mut());
        let imap = ty_inode_map(cp.arena_mut());
        let vs = cp.arena_mut().mk_fvar(0, sc);
        let vm = cp.arena_mut().mk_fvar(1, imap);
        let vino = cp.arena_mut().mk_fvar(2, nat);
        let vk = cp.arena_mut().mk_fvar(3, nat);
        let vbad = cp.arena_mut().mk_fvar(4, s4k);

        let h_tm = mk_honest_drive(cp.arena_mut(), vs);
        let h_honest = cp.assume(h_tm);
        let hu_s = {
            let zi = cp.arena_mut().mk_fvar(1, nat);
            let zk = cp.arena_mut().mk_fvar(2, nat);
            let lc = mk_app2(cp.arena_mut(), mk_sched_lying_corrupt(cp.arena_mut(), vs), zi, zk);
            let eq = cp.arena_mut().mk_eq_typed(os4k, lc, mk_none(cp.arena_mut(), s4k));
            let rhs = mk_c_forall(cp.arena_mut(), 1, nat, mk_c_forall(cp.arena_mut(), 2, nat, eq));
            cp.arena_mut().mk_eq_typed(b, h_tm, rhs)
        };
        let hu = cp.ref_thm(ct.honest_drive_unfold, hu_s);
        let all_ik = cp.eq_mp(hu, h_honest)?;
        let all_k = cp.forall_elim(l, all_ik, vino)?;

        let alc_s = {
            let lc_k = mk_app2(cp.arena_mut(), mk_sched_lying_corrupt(cp.arena_mut(), vs), vino, vk);
            let all_none = mk_c_forall(cp.arena_mut(), 3, nat, cp.arena_mut().mk_eq_typed(os4k, lc_k, mk_none(cp.arena_mut(), s4k)));
            let m_ino = cp.arena_mut().mk_app(vm, vino);
            let nz = mk_nat_zero(cp.arena_mut());
            let len_m = mk_list_len(cp.arena_mut(), s4k, m_ino);
            let orig_k = mk_list_nth_or(cp.arena_mut(), s4k, mk_sector4k_zero(cp.arena_mut()), vk, m_ino);
            let on_some = mk_lam(cp.arena_mut(), 4, s4k, vbad);
            let cell_fn = mk_lam(cp.arena_mut(), 3, nat, mk_opt_case(cp.arena_mut(), s4k, s4k, lc_k, orig_k, on_some));
            let corrupted = mk_tabulate_from(cp.arena_mut(), s4k, nz, len_m, cell_fn);
            let rhs = mk_lam(cp.arena_mut(), 2, nat, mk_c_cond(cp.arena_mut(), ls4k, all_none, m_ino, corrupted));
            cp.arena_mut().mk_eq_typed(imap, mk_apply_lying_corrupt(cp.arena_mut(), vs, vm), rhs)
        };
        let alc = cp.ref_thm(apply_lying_corrupt_unfold, alc_s);
        let r_ino = cp.refl(vino)?;
        let s1 = cp.mk_comb(alc, r_ino)?;
        let (_, _, s1_rhs) = cp.arena().dest_eq(s1.concl)?;
        let (abs_tm, _) = crate::logic::dest_app(cp.arena(), s1_rhs)?;
        let s2 = cp.beta(abs_tm, vino)?;
        let (_, _, s2_rhs) = cp.arena().dest_eq(s2.concl)?;
        let (c_app, else_tm) = crate::logic::dest_app(cp.arena(), s2_rhs)?;
        let (_, then_tm) = crate::logic::dest_app(cp.arena(), c_app)?;
        let s3 = cp_cond_of_true(cp, l, ls4k, all_k, then_tm, else_tm)?;
        let pt_eq = cp.trans_chain(&[s1, s2, s3])?;
        let fn_eq = cp.fun_ext_from_pointwise(2, nat, pt_eq)?;
        cp.disch(l, h_tm, fn_eq)
    })?;

    // 6. APPLY_DIR_LIST dm ds
    let apply_dl_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let bs = ty_bytes(a);
        let opt_ino = ty_option(a, nat);
        let dk = ty_dir_key(a);
        let dmap = ty_dir_map(a);
        let p_bo = ty_pair(a, bs, opt_ino);
        let dd = ty_dirty_dir(a);
        let ddl = ty_list(a, dd);
        let dmdm = a.ty_fun(dmap, dmap);
        let vdm = a.mk_fvar(0, dmap);
        let vds = a.mk_fvar(1, ddl);
        let ve = a.mk_fvar(2, dd);
        let vrec = a.mk_fvar(3, dmdm);
        let vdm0 = a.mk_fvar(4, dmap);
        let vk = a.mk_fvar(5, dk);
        let base = mk_lam(a, 4, dmap, vdm0);
        let e_dir = mk_fst(a, nat, p_bo, ve);
        let e_rest = mk_snd(a, nat, p_bo, ve);
        let e_name = mk_fst(a, bs, opt_ino, e_rest);
        let e_val = mk_snd(a, bs, opt_ino, e_rest);
        let e_key = mk_pair(a, nat, bs, e_dir, e_name);
        let upd_dm = mk_lam(
            a,
            5,
            dk,
            mk_c_cond(a, opt_ino, a.mk_eq_typed(dk, vk, e_key), e_val, a.mk_app(vdm0, vk)),
        );
        let step = mk_lam_many(a, &[(2, dd), (3, dmdm), (4, dmap)], a.mk_app(vrec, upd_dm));
        let fld = mk_list_fold(a, dd, dmdm, base, step, vds);
        Ok(mk_lam_many(a, &[(0, dmap), (1, ddl)], a.mk_app(fld, vdm)))
    };
    let apply_dir_list_def = admit_def_const_safe(
        core,
        C_APPLY_DIR_LIST,
        0,
        register_posix_disk_sigs,
        apply_dl_rhs,
    )?;
    let apply_dir_list_unfold = admit_unfold_safe(
        core,
        C_APPLY_DIR_LIST,
        0,
        apply_dir_list_def,
        |a| vec![ty_dir_map(a), ty_list(a, ty_dirty_dir(a))],
        register_posix_disk_sigs,
        apply_dl_rhs,
    )?;

    let apply_dir_list_nil = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let opt_ino = ty_option(cp.arena_mut(), nat);
        let dk = ty_dir_key(cp.arena_mut());
        let dmap = ty_dir_map(cp.arena_mut());
        let p_bo = ty_pair(cp.arena_mut(), bs, opt_ino);
        let dd = ty_dirty_dir(cp.arena_mut());
        let ddl = ty_list(cp.arena_mut(), dd);
        let dmdm = cp.arena_mut().ty_fun(dmap, dmap);
        let vdm = cp.arena_mut().mk_fvar(0, dmap);
        let vds = cp.arena_mut().mk_fvar(1, ddl);
        let ve = cp.arena_mut().mk_fvar(2, dd);
        let vrec = cp.arena_mut().mk_fvar(3, dmdm);
        let vdm0 = cp.arena_mut().mk_fvar(4, dmap);
        let vk = cp.arena_mut().mk_fvar(5, dk);
        let base = mk_lam(cp.arena_mut(), 4, dmap, vdm0);
        let e_dir = mk_fst(cp.arena_mut(), nat, p_bo, ve);
        let e_rest = mk_snd(cp.arena_mut(), nat, p_bo, ve);
        let e_name = mk_fst(cp.arena_mut(), bs, opt_ino, e_rest);
        let e_val = mk_snd(cp.arena_mut(), bs, opt_ino, e_rest);
        let e_key = mk_pair(cp.arena_mut(), nat, bs, e_dir, e_name);
        let upd_dm = mk_lam(
            cp.arena_mut(),
            5,
            dk,
            mk_c_cond(
                cp.arena_mut(),
                opt_ino,
                cp.arena_mut().mk_eq_typed(dk, vk, e_key),
                e_val,
                cp.arena_mut().mk_app(vdm0, vk),
            ),
        );
        let step = mk_lam_many(
            cp.arena_mut(),
            &[(2, dd), (3, dmdm), (4, dmap)],
            cp.arena_mut().mk_app(vrec, upd_dm),
        );
        let nil_dd = mk_nil(cp.arena_mut(), dd);
        let unf_s = {
            let lhs = mk_apply_dir_list(cp.arena_mut(), vdm, vds);
            let fld = mk_list_fold(cp.arena_mut(), dd, dmdm, base, step, vds);
            let rhs = cp.arena_mut().mk_app(fld, vdm);
            cp.arena_mut().mk_eq_typed(dmap, lhs, rhs)
        };
        let u = cp.use_lemma(apply_dir_list_unfold, unf_s, vec![], vec![(1, ddl, nil_dd)])?;
        let fnil = cp_list_fold_nil(cp, nl, dd, dmdm, base, step)?;
        let rdm = cp.refl(vdm)?;
        let s1 = cp.mk_comb(fnil, rdm)?;
        let s2 = cp.beta(base, vdm)?;
        cp.trans_chain(&[u, s1, s2])
    })?;

    let apply_dir_list_cons = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let opt_ino = ty_option(cp.arena_mut(), nat);
        let dk = ty_dir_key(cp.arena_mut());
        let dmap = ty_dir_map(cp.arena_mut());
        let p_bo = ty_pair(cp.arena_mut(), bs, opt_ino);
        let dd = ty_dirty_dir(cp.arena_mut());
        let ddl = ty_list(cp.arena_mut(), dd);
        let dmdm = cp.arena_mut().ty_fun(dmap, dmap);
        let vdm = cp.arena_mut().mk_fvar(0, dmap);
        let vds = cp.arena_mut().mk_fvar(1, ddl);
        let vh = cp.arena_mut().mk_fvar(2, dd);
        let vt = cp.arena_mut().mk_fvar(3, ddl);
        let ve = cp.arena_mut().mk_fvar(4, dd);
        let vrec = cp.arena_mut().mk_fvar(5, dmdm);
        let vdm0 = cp.arena_mut().mk_fvar(6, dmap);
        let vk = cp.arena_mut().mk_fvar(7, dk);
        let base = mk_lam(cp.arena_mut(), 6, dmap, vdm0);
        let e_dir = mk_fst(cp.arena_mut(), nat, p_bo, ve);
        let e_rest = mk_snd(cp.arena_mut(), nat, p_bo, ve);
        let e_name = mk_fst(cp.arena_mut(), bs, opt_ino, e_rest);
        let e_val = mk_snd(cp.arena_mut(), bs, opt_ino, e_rest);
        let e_key = mk_pair(cp.arena_mut(), nat, bs, e_dir, e_name);
        let upd_dm = mk_lam(
            cp.arena_mut(),
            7,
            dk,
            mk_c_cond(
                cp.arena_mut(),
                opt_ino,
                cp.arena_mut().mk_eq_typed(dk, vk, e_key),
                e_val,
                cp.arena_mut().mk_app(vdm0, vk),
            ),
        );
        let step = mk_lam_many(
            cp.arena_mut(),
            &[(4, dd), (5, dmdm), (6, dmap)],
            cp.arena_mut().mk_app(vrec, upd_dm),
        );
        let cht = mk_cons(cp.arena_mut(), dd, vh, vt);
        let unf_s = {
            let lhs = mk_apply_dir_list(cp.arena_mut(), vdm, vds);
            let fld = mk_list_fold(cp.arena_mut(), dd, dmdm, base, step, vds);
            let rhs = cp.arena_mut().mk_app(fld, vdm);
            cp.arena_mut().mk_eq_typed(dmap, lhs, rhs)
        };
        let u1 = cp.use_lemma(apply_dir_list_unfold, unf_s, vec![], vec![(1, ddl, cht)])?;
        let fc = cp_list_fold_cons(cp, nl, dd, dmdm, base, step, vh, vt)?;
        let rdm = cp.refl(vdm)?;
        let s1 = cp.mk_comb(fc, rdm)?;
        let fld_t = mk_list_fold(cp.arena_mut(), dd, dmdm, base, step, vt);
        let br = cp.beta_reduce_n(step, &[vh, fld_t, vdm])?;
        let (_, _, br_rhs) = cp.arena().dest_eq(br.concl)?;
        let (_, upd_vh) = crate::logic::dest_app(cp.arena(), br_rhs)?;
        let u2 = cp.use_lemma(
            apply_dir_list_unfold,
            unf_s,
            vec![],
            vec![(0, dmap, upd_vh), (1, ddl, vt)],
        )?;
        let u2_s = cp.sym(u2)?;
        cp.trans_chain(&[u1, s1, br, u2_s])
    })?;

    // apply_dir_list_preserves_other:
    // (∀e. LIST_MEM e ds ==> ¬(PAIR (FST e) (FST (SND e)) = k)) ==> APPLY_DIR_LIST dm ds k = dm k
    let apply_dir_list_preserves_other =
        admit_factored_thm(core, register_posix_disk_sigs, |cp| {
            let nat = ty_nat(cp.arena_mut());
            let bs = ty_bytes(cp.arena_mut());
            let opt_ino = ty_option(cp.arena_mut(), nat);
            let dk = ty_dir_key(cp.arena_mut());
            let dmap = ty_dir_map(cp.arena_mut());
            let p_bo = ty_pair(cp.arena_mut(), bs, opt_ino);
            let dd = ty_dirty_dir(cp.arena_mut());
            let ddl = ty_list(cp.arena_mut(), dd);
            let vds = cp.arena_mut().mk_fvar(0, ddl);
            let vdm = cp.arena_mut().mk_fvar(1, dmap);
            let vk = cp.arena_mut().mk_fvar(2, dk);
            let ve = cp.arena_mut().mk_fvar(3, dd);
            let vh = cp.arena_mut().mk_fvar(4, dd);
            let vt = cp.arena_mut().mk_fvar(5, ddl);

            let mk_ekey = |a: &mut HolArena, e: TermId| -> TermId {
                let d = mk_fst(a, nat, p_bo, e);
                let n = mk_fst(a, bs, opt_ino, mk_snd(a, nat, p_bo, e));
                mk_pair(a, nat, bs, d, n)
            };
            let mk_hyp = |a: &mut HolArena, xs: TermId| -> TermId {
                let mem = mk_list_mem(a, dd, ve, xs);
                let neq = mk_c_not(a, a.mk_eq_typed(dk, mk_ekey(a, ve), vk));
                mk_c_forall(a, 3, dd, mk_c_imp(a, mem, neq))
            };
            let pbody = {
                let hyp = mk_hyp(cp.arena_mut(), vds);
                let lhs = cp.arena_mut().mk_app(mk_apply_dir_list(cp.arena_mut(), vdm, vds), vk);
                let rhs = cp.arena_mut().mk_app(vdm, vk);
                let eq = cp.arena_mut().mk_eq_typed(opt_ino, lhs, rhs);
                mk_c_forall(cp.arena_mut(), 1, dmap, mk_c_imp(cp.arena_mut(), hyp, eq))
            };
            let pred = mk_lam(cp.arena_mut(), 0, ddl, pbody);

            let base = {
                let nil_dd = mk_nil(cp.arena_mut(), dd);
                let hyp = mk_hyp(cp.arena_mut(), nil_dd);
                let adn_s = {
                    let zdm = cp.arena_mut().mk_fvar(0, dmap);
                    cp.arena_mut().mk_eq_typed(dmap, mk_apply_dir_list(cp.arena_mut(), zdm, nil_dd), zdm)
                };
                let an = cp.use_lemma(apply_dir_list_nil, adn_s, vec![], vec![(0, dmap, vdm)])?;
                let rk = cp.refl(vk)?;
                let eq = cp.mk_comb(an, rk)?;
                let imp = cp.disch(l, hyp, eq)?;
                cp.forall_intro(l, 1, dmap, imp)?
            };
            let step = {
                let cht = mk_cons(cp.arena_mut(), dd, vh, vt);
                let ih_tm = {
                    let hyp = mk_hyp(cp.arena_mut(), vt);
                    let lhs = cp.arena_mut().mk_app(mk_apply_dir_list(cp.arena_mut(), vdm, vt), vk);
                    let rhs = cp.arena_mut().mk_app(vdm, vk);
                    let eq = cp.arena_mut().mk_eq_typed(opt_ino, lhs, rhs);
                    mk_c_forall(cp.arena_mut(), 1, dmap, mk_c_imp(cp.arena_mut(), hyp, eq))
                };
                let ih = cp.assume(ih_tm);
                let hyp_c = mk_hyp(cp.arena_mut(), cht);
                let hc = cp.assume(hyp_c);

                let mem_here_s = {
                    let tv0 = cp.arena_mut().ty_var(0);
                    let l0 = ty_list(cp.arena_mut(), tv0);
                    let zx = cp.arena_mut().mk_fvar(0, tv0);
                    let zt = cp.arena_mut().mk_fvar(3, l0);
                    mk_list_mem(cp.arena_mut(), tv0, zx, mk_cons(cp.arena_mut(), tv0, zx, zt))
                };
                let mh = cp.use_lemma(
                    lc.list_mem_here,
                    mem_here_s,
                    vec![(0, dd)],
                    vec![(0, dd, vh), (3, ddl, vt)],
                )?;
                let h_vh = cp.forall_elim(l, hc, vh)?;
                let neq_hk = cp.mp(l, h_vh, mh)?;
                let neq_kh = cp_neq_sym(cp, l, dk, mk_ekey(cp.arena_mut(), vh), vk, neq_hk)?;

                let hyp_t = {
                    let mt = mk_list_mem(cp.arena_mut(), dd, ve, vt);
                    let h_mt = cp.assume(mt);
                    let mem_there_s = {
                        let tv0 = cp.arena_mut().ty_var(0);
                        let l0 = ty_list(cp.arena_mut(), tv0);
                        let zx = cp.arena_mut().mk_fvar(0, tv0);
                        let ze = cp.arena_mut().mk_fvar(2, tv0);
                        let zt = cp.arena_mut().mk_fvar(3, l0);
                        mk_c_imp(
                            cp.arena_mut(),
                            mk_list_mem(cp.arena_mut(), tv0, zx, zt),
                            mk_list_mem(cp.arena_mut(), tv0, zx, mk_cons(cp.arena_mut(), tv0, ze, zt)),
                        )
                    };
                    let mth = cp.use_lemma(
                        lc.list_mem_there,
                        mem_there_s,
                        vec![(0, dd)],
                        vec![(0, dd, ve), (2, dd, vh), (3, ddl, vt)],
                    )?;
                    let m_cht = cp.mp(l, mth, h_mt)?;
                    let h_ve = cp.forall_elim(l, hc, ve)?;
                    let neq_ek = cp.mp(l, h_ve, m_cht)?;
                    let imp = cp.disch(l, mt, neq_ek)?;
                    cp.forall_intro(l, 3, dd, imp)?
                };

                let ad_cons_s = {
                    let zdm = cp.arena_mut().mk_fvar(0, dmap);
                    let zh = cp.arena_mut().mk_fvar(2, dd);
                    let zt = cp.arena_mut().mk_fvar(3, ddl);
                    let zk = cp.arena_mut().mk_fvar(7, dk);
                    let h_key = mk_ekey(cp.arena_mut(), zh);
                    let h_val = mk_snd(cp.arena_mut(), bs, opt_ino, mk_snd(cp.arena_mut(), nat, p_bo, zh));
                    let upd = mk_lam(
                        cp.arena_mut(),
                        7,
                        dk,
                        mk_c_cond(
                            cp.arena_mut(),
                            opt_ino,
                            cp.arena_mut().mk_eq_typed(dk, zk, h_key),
                            h_val,
                            cp.arena_mut().mk_app(zdm, zk),
                        ),
                    );
                    let lhs = mk_apply_dir_list(cp.arena_mut(), zdm, mk_cons(cp.arena_mut(), dd, zh, zt));
                    let rhs = mk_apply_dir_list(cp.arena_mut(), upd, zt);
                    cp.arena_mut().mk_eq_typed(dmap, lhs, rhs)
                };
                let adc = cp.use_lemma(
                    apply_dir_list_cons,
                    ad_cons_s,
                    vec![],
                    vec![(0, dmap, vdm), (2, dd, vh), (3, ddl, vt)],
                )?;
                let (_, _, adc_rhs) = cp.arena().dest_eq(adc.concl)?;
                let (app_upd, _) = crate::logic::dest_app(cp.arena(), adc_rhs)?;
                let (_, upd_vh) = crate::logic::dest_app(cp.arena(), app_upd)?;
                let rk = cp.refl(vk)?;
                let s1 = cp.mk_comb(adc, rk)?;
                let ih_next = cp.forall_elim(l, ih, upd_vh)?;
                let s2 = cp.mp(l, ih_next, hyp_t)?;
                let s3 = cp.beta(upd_vh, vk)?;
                let (_, _, s3_rhs) = cp.arena().dest_eq(s3.concl)?;
                let (c_app, else_tm) = crate::logic::dest_app(cp.arena(), s3_rhs)?;
                let (_, then_tm) = crate::logic::dest_app(cp.arena(), c_app)?;
                let s4 = cp_cond_of_false(cp, l, opt_ino, neq_kh, then_tm, else_tm)?;
                let eq = cp.trans_chain(&[s1, s2, s3, s4])?;
                let imp1 = cp.disch(l, hyp_c, eq)?;
                let all_dm = cp.forall_intro(l, 1, dmap, imp1)?;
                let imp = cp.disch(l, ih_tm, all_dm)?;
                cp.forall_intro_many(l, &[(4, dd), (5, ddl)], imp)?
            };
            let all = cp.list_ind(nl, dd, pred, base, step)?;
            let e1 = cp.forall_elim(l, all, vds)?;
            cp.forall_elim(l, e1, vdm)
        })?;

    // apply_dir_list_binary_choice:
    // (∀e. LIST_MEM e ds ==> PAIR (FST e) (FST (SND e)) = k ==> SND (SND e) = v_new)
    //   ==> (APPLY_DIR_LIST dm ds k = dm k ∨ APPLY_DIR_LIST dm ds k = v_new)
    let apply_dir_list_binary_choice =
        admit_factored_thm(core, register_posix_disk_sigs, |cp| {
            let nat = ty_nat(cp.arena_mut());
            let bs = ty_bytes(cp.arena_mut());
            let opt_ino = ty_option(cp.arena_mut(), nat);
            let dk = ty_dir_key(cp.arena_mut());
            let dmap = ty_dir_map(cp.arena_mut());
            let p_bo = ty_pair(cp.arena_mut(), bs, opt_ino);
            let dd = ty_dirty_dir(cp.arena_mut());
            let ddl = ty_list(cp.arena_mut(), dd);
            let vds = cp.arena_mut().mk_fvar(0, ddl);
            let vdm = cp.arena_mut().mk_fvar(1, dmap);
            let vk = cp.arena_mut().mk_fvar(2, dk);
            let vnew = cp.arena_mut().mk_fvar(3, opt_ino);
            let ve = cp.arena_mut().mk_fvar(4, dd);
            let vh = cp.arena_mut().mk_fvar(5, dd);
            let vt = cp.arena_mut().mk_fvar(6, ddl);

            let mk_ekey = |a: &mut HolArena, e: TermId| -> TermId {
                let d = mk_fst(a, nat, p_bo, e);
                let n = mk_fst(a, bs, opt_ino, mk_snd(a, nat, p_bo, e));
                mk_pair(a, nat, bs, d, n)
            };
            let mk_eval = |a: &mut HolArena, e: TermId| -> TermId {
                mk_snd(a, bs, opt_ino, mk_snd(a, nat, p_bo, e))
            };
            let mk_hyp = |a: &mut HolArena, xs: TermId| -> TermId {
                let mem = mk_list_mem(a, dd, ve, xs);
                let eq_k = a.mk_eq_typed(dk, mk_ekey(a, ve), vk);
                let eq_v = a.mk_eq_typed(opt_ino, mk_eval(a, ve), vnew);
                mk_c_forall(a, 4, dd, mk_c_imp(a, mem, mk_c_imp(a, eq_k, eq_v)))
            };
            let mk_goal = |a: &mut HolArena, dm: TermId, xs: TermId| -> TermId {
                let lhs = a.mk_app(mk_apply_dir_list(a, dm, xs), vk);
                let e1 = a.mk_eq_typed(opt_ino, lhs, a.mk_app(dm, vk));
                let e2 = a.mk_eq_typed(opt_ino, lhs, vnew);
                mk_c_or(a, e1, e2)
            };
            let pbody = {
                let hyp = mk_hyp(cp.arena_mut(), vds);
                let g = mk_goal(cp.arena_mut(), vdm, vds);
                mk_c_forall(cp.arena_mut(), 1, dmap, mk_c_imp(cp.arena_mut(), hyp, g))
            };
            let pred = mk_lam(cp.arena_mut(), 0, ddl, pbody);

            let base = {
                let nil_dd = mk_nil(cp.arena_mut(), dd);
                let hyp = mk_hyp(cp.arena_mut(), nil_dd);
                let adn_s = {
                    let zdm = cp.arena_mut().mk_fvar(0, dmap);
                    cp.arena_mut().mk_eq_typed(dmap, mk_apply_dir_list(cp.arena_mut(), zdm, nil_dd), zdm)
                };
                let an = cp.use_lemma(apply_dir_list_nil, adn_s, vec![], vec![(0, dmap, vdm)])?;
                let rk = cp.refl(vk)?;
                let eq = cp.mk_comb(an, rk)?;
                let lhs = cp.arena_mut().mk_app(mk_apply_dir_list(cp.arena_mut(), vdm, nil_dd), vk);
                let e2 = cp.arena_mut().mk_eq_typed(opt_ino, lhs, vnew);
                let disj = cp.or_intro_l(l, eq, e2)?;
                let imp = cp.disch(l, hyp, disj)?;
                cp.forall_intro(l, 1, dmap, imp)?
            };
            let step = {
                let cht = mk_cons(cp.arena_mut(), dd, vh, vt);
                let ih_tm = {
                    let hyp = mk_hyp(cp.arena_mut(), vt);
                    let g = mk_goal(cp.arena_mut(), vdm, vt);
                    mk_c_forall(cp.arena_mut(), 1, dmap, mk_c_imp(cp.arena_mut(), hyp, g))
                };
                let ih = cp.assume(ih_tm);
                let hyp_c = mk_hyp(cp.arena_mut(), cht);
                let hc = cp.assume(hyp_c);

                let ad_cons_s = {
                    let zdm = cp.arena_mut().mk_fvar(0, dmap);
                    let zh = cp.arena_mut().mk_fvar(2, dd);
                    let zt = cp.arena_mut().mk_fvar(3, ddl);
                    let zk = cp.arena_mut().mk_fvar(7, dk);
                    let h_key = mk_ekey(cp.arena_mut(), zh);
                    let h_val = mk_eval(cp.arena_mut(), zh);
                    let upd = mk_lam(
                        cp.arena_mut(),
                        7,
                        dk,
                        mk_c_cond(
                            cp.arena_mut(),
                            opt_ino,
                            cp.arena_mut().mk_eq_typed(dk, zk, h_key),
                            h_val,
                            cp.arena_mut().mk_app(zdm, zk),
                        ),
                    );
                    let lhs = mk_apply_dir_list(cp.arena_mut(), zdm, mk_cons(cp.arena_mut(), dd, zh, zt));
                    let rhs = mk_apply_dir_list(cp.arena_mut(), upd, zt);
                    cp.arena_mut().mk_eq_typed(dmap, lhs, rhs)
                };
                let adc = cp.use_lemma(
                    apply_dir_list_cons,
                    ad_cons_s,
                    vec![],
                    vec![(0, dmap, vdm), (2, dd, vh), (3, ddl, vt)],
                )?;
                let (_, _, adc_rhs) = cp.arena().dest_eq(adc.concl)?;
                let (app_upd, _) = crate::logic::dest_app(cp.arena(), adc_rhs)?;
                let (_, upd_vh) = crate::logic::dest_app(cp.arena(), app_upd)?;
                let rk = cp.refl(vk)?;
                let s1 = cp.mk_comb(adc, rk)?; // apply dm (vh::vt) k = apply upd_vh vt k

                let hyp_t = {
                    let mt = mk_list_mem(cp.arena_mut(), dd, ve, vt);
                    let h_mt = cp.assume(mt);
                    let mem_there_s = {
                        let tv0 = cp.arena_mut().ty_var(0);
                        let l0 = ty_list(cp.arena_mut(), tv0);
                        let zx = cp.arena_mut().mk_fvar(0, tv0);
                        let ze = cp.arena_mut().mk_fvar(2, tv0);
                        let zt = cp.arena_mut().mk_fvar(3, l0);
                        mk_c_imp(
                            cp.arena_mut(),
                            mk_list_mem(cp.arena_mut(), tv0, zx, zt),
                            mk_list_mem(cp.arena_mut(), tv0, zx, mk_cons(cp.arena_mut(), tv0, ze, zt)),
                        )
                    };
                    let mth = cp.use_lemma(
                        lc.list_mem_there,
                        mem_there_s,
                        vec![(0, dd)],
                        vec![(0, dd, ve), (2, dd, vh), (3, ddl, vt)],
                    )?;
                    let m_cht = cp.mp(l, mth, h_mt)?;
                    let h_ve = cp.forall_elim(l, hc, ve)?;
                    let res = cp.mp(l, h_ve, m_cht)?;
                    let imp = cp.disch(l, mt, res)?;
                    cp.forall_intro(l, 4, dd, imp)?
                };

                let ih_next = cp.forall_elim(l, ih, upd_vh)?;
                let disj_next = cp.mp(l, ih_next, hyp_t)?; // apply upd_vh vt k = upd_vh k ∨ apply upd_vh vt k = vnew

                let lhs_c = cp.arena_mut().mk_app(mk_apply_dir_list(cp.arena_mut(), vdm, cht), vk);
                let dm_k = cp.arena_mut().mk_app(vdm, vk);
                let g_e1 = cp.arena_mut().mk_eq_typed(opt_ino, lhs_c, dm_k);
                let g_e2 = cp.arena_mut().mk_eq_typed(opt_ino, lhs_c, vnew);

                let lhs_n = cp.arena_mut().mk_app(mk_apply_dir_list(cp.arena_mut(), upd_vh, vt), vk);
                let upd_k = cp.arena_mut().mk_app(upd_vh, vk);
                let d1_tm = cp.arena_mut().mk_eq_typed(opt_ino, lhs_n, upd_k);
                let d2_tm = cp.arena_mut().mk_eq_typed(opt_ino, lhs_n, vnew);

                // Branch 2: apply upd_vh vt k = vnew -> apply dm (vh::vt) k = vnew
                let br2 = {
                    let h2 = cp.assume(d2_tm);
                    let eq = cp.trans(s1, h2)?;
                    let r = cp.or_intro_r(l, g_e1, eq)?;
                    cp.disch(l, d2_tm, r)?
                };
                // Branch 1: apply upd_vh vt k = upd_vh k -> case split on (vk = ekey vh)
                let br1 = {
                    let h1 = cp.assume(d1_tm);
                    let eq_upd = cp.trans(s1, h1)?;
                    let b_upd = cp.beta(upd_vh, vk)?;
                    let eq_cond = cp.trans(eq_upd, b_upd)?;
                    let h_key = mk_ekey(cp.arena_mut(), vh);
                    let h_val = mk_eval(cp.arena_mut(), vh);
                    let eq_kh_tm = cp.arena_mut().mk_eq_typed(dk, vk, h_key);
                    let neq_kh_tm = mk_c_not(cp.arena_mut(), eq_kh_tm);
                    let em = cp.excluded_middle(l, eq_kh_tm);

                    let c_eq = {
                        let heq = cp.assume(eq_kh_tm);
                        let ct_s = cp_cond_of_true(cp, l, opt_ino, heq, h_val, dm_k)?;
                        let mem_here_s = {
                            let tv0 = cp.arena_mut().ty_var(0);
                            let l0 = ty_list(cp.arena_mut(), tv0);
                            let zx = cp.arena_mut().mk_fvar(0, tv0);
                            let zt = cp.arena_mut().mk_fvar(3, l0);
                            mk_list_mem(cp.arena_mut(), tv0, zx, mk_cons(cp.arena_mut(), tv0, zx, zt))
                        };
                        let mh = cp.use_lemma(
                            lc.list_mem_here,
                            mem_here_s,
                            vec![(0, dd)],
                            vec![(0, dd, vh), (3, ddl, vt)],
                        )?;
                        let h_vh = cp.forall_elim(l, hc, vh)?;
                        let imp_v = cp.mp(l, h_vh, mh)?;
                        let eq_hk = cp.sym(heq)?;
                        let v_eq_new = cp.mp(l, imp_v, eq_hk)?;
                        let eq = cp.trans_chain(&[eq_cond, ct_s, v_eq_new])?;
                        let r = cp.or_intro_r(l, g_e1, eq)?;
                        cp.disch(l, eq_kh_tm, r)?
                    };
                    let c_neq = {
                        let hneq = cp.assume(neq_kh_tm);
                        let cf_s = cp_cond_of_false(cp, l, opt_ino, hneq, h_val, dm_k)?;
                        let eq = cp.trans(eq_cond, cf_s)?;
                        let r = cp.or_intro_l(l, eq, g_e2)?;
                        cp.disch(l, neq_kh_tm, r)?
                    };
                    let res = cp.or_elim(l, em, c_eq, c_neq)?;
                    cp.disch(l, d1_tm, res)?
                };

                let res = cp.or_elim(l, disj_next, br1, br2)?;
                let imp1 = cp.disch(l, hyp_c, res)?;
                let all_dm = cp.forall_intro(l, 1, dmap, imp1)?;
                let imp = cp.disch(l, ih_tm, all_dm)?;
                cp.forall_intro_many(l, &[(5, dd), (6, ddl)], imp)?
            };
            let all = cp.list_ind(nl, dd, pred, base, step)?;
            let e1 = cp.forall_elim(l, all, vds)?;
            cp.forall_elim(l, e1, vdm)
        })?;

    // 7. Disk transitions: write_sector, fsync_file, close_fd, rename, fsync_dir, log_fault, spontaneous_flush_rel, crash_step, handler
    let disk_write_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let s4k = ty_sector4k(a);
        let disk = ty_posix_disk(a);
        let dw = ty_dirty_write(a);
        let p_ns = ty_pair(a, nat, s4k);
        let vd = a.mk_fvar(0, disk);
        let vino = a.mk_fvar(1, nat);
        let vsec = a.mk_fvar(2, nat);
        let vval = a.mk_fvar(3, s4k);
        let entry = mk_pair(a, nat, p_ns, vino, mk_pair(a, nat, s4k, vsec, vval));
        let inodes_new = mk_inode_map_set(a, mk_disk_inodes(a, vd), entry);
        let single = mk_cons(a, dw, entry, mk_nil(a, dw));
        let dw_new = mk_append(a, dw, mk_disk_dirty_writes(a, vd), single);
        let body = mk_posix_disk(
            a,
            inodes_new,
            mk_disk_durable_inodes(a, vd),
            dw_new,
            mk_disk_dir_entries(a, vd),
            mk_disk_durable_dir(a, vd),
            mk_disk_dirty_dirs(a, vd),
            mk_disk_open_fds(a, vd),
            mk_disk_fault_log(a, vd),
        );
        Ok(mk_lam_many(a, &[(0, disk), (1, nat), (2, nat), (3, s4k)], body))
    };
    let disk_write_sector_def = admit_def_const_safe(
        core,
        C_DISK_WRITE_SECTOR,
        0,
        register_posix_disk_sigs,
        disk_write_rhs,
    )?;
    let disk_write_sector_unfold = admit_unfold_safe(
        core,
        C_DISK_WRITE_SECTOR,
        0,
        disk_write_sector_def,
        |a| vec![ty_posix_disk(a), ty_nat(a), ty_nat(a), ty_sector4k(a)],
        register_posix_disk_sigs,
        disk_write_rhs,
    )?;

    let disk_fsync_file_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let s4k = ty_sector4k(a);
        let p_ns = ty_pair(a, nat, s4k);
        let disk = ty_posix_disk(a);
        let dw = ty_dirty_write(a);
        let vd = a.mk_fvar(0, disk);
        let vino = a.mk_fvar(1, nat);
        let vw = a.mk_fvar(2, dw);
        let is_ino = mk_lam(a, 2, dw, a.mk_eq_typed(nat, mk_fst(a, nat, p_ns, vw), vino));
        let not_ino = mk_lam(a, 2, dw, mk_c_not(a, a.mk_eq_typed(nat, mk_fst(a, nat, p_ns, vw), vino)));
        let dw_cur = mk_disk_dirty_writes(a, vd);
        let to_commit = mk_list_filter(a, dw, is_ino, dw_cur);
        let remaining = mk_list_filter(a, dw, not_ino, dw_cur);
        let dur_new = mk_apply_write_list(a, mk_disk_durable_inodes(a, vd), to_commit);
        let body = mk_posix_disk(
            a,
            mk_disk_inodes(a, vd),
            dur_new,
            remaining,
            mk_disk_dir_entries(a, vd),
            mk_disk_durable_dir(a, vd),
            mk_disk_dirty_dirs(a, vd),
            mk_disk_open_fds(a, vd),
            mk_disk_fault_log(a, vd),
        );
        Ok(mk_lam_many(a, &[(0, disk), (1, nat)], body))
    };
    let disk_fsync_file_def = admit_def_const_safe(
        core,
        C_DISK_FSYNC_FILE,
        0,
        register_posix_disk_sigs,
        disk_fsync_file_rhs,
    )?;
    let disk_fsync_file_unfold = admit_unfold_safe(
        core,
        C_DISK_FSYNC_FILE,
        0,
        disk_fsync_file_def,
        |a| vec![ty_posix_disk(a), ty_nat(a)],
        register_posix_disk_sigs,
        disk_fsync_file_rhs,
    )?;

    let disk_close_fd_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let u32_t = ty_bv32(a);
        let fdt = ty_fd_target(a);
        let ofdt = ty_option(a, fdt);
        let disk = ty_posix_disk(a);
        let vd = a.mk_fvar(0, disk);
        let vfd = a.mk_fvar(1, u32_t);
        let vf2 = a.mk_fvar(2, u32_t);
        let fds_new = mk_lam(
            a,
            2,
            u32_t,
            mk_c_cond(
                a,
                ofdt,
                a.mk_eq_typed(u32_t, vf2, vfd),
                mk_none(a, fdt),
                a.mk_app(mk_disk_open_fds(a, vd), vf2),
            ),
        );
        let body = mk_posix_disk(
            a,
            mk_disk_inodes(a, vd),
            mk_disk_durable_inodes(a, vd),
            mk_disk_dirty_writes(a, vd),
            mk_disk_dir_entries(a, vd),
            mk_disk_durable_dir(a, vd),
            mk_disk_dirty_dirs(a, vd),
            fds_new,
            mk_disk_fault_log(a, vd),
        );
        Ok(mk_lam_many(a, &[(0, disk), (1, u32_t)], body))
    };
    let disk_close_fd_def = admit_def_const_safe(
        core,
        C_DISK_CLOSE_FD,
        0,
        register_posix_disk_sigs,
        disk_close_fd_rhs,
    )?;
    let disk_close_fd_unfold = admit_unfold_safe(
        core,
        C_DISK_CLOSE_FD,
        0,
        disk_close_fd_def,
        |a| vec![ty_posix_disk(a), ty_bv32(a)],
        register_posix_disk_sigs,
        disk_close_fd_rhs,
    )?;

    // DISK_RENAME d od on nd nn:
    //   src = dir_entries d (od, on)
    //   dir_entries' k = COND (k = (nd, nn)) src (COND (k = (od, on)) NONE (dir_entries d k))
    //   dirty_dirs' = APPEND (dirty_dirs d) [(nd, nn, src); (od, on, NONE)]
    //   durable_dir UNTOUCHED!
    let disk_rename_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let bs = ty_bytes(a);
        let opt_ino = ty_option(a, nat);
        let dk = ty_dir_key(a);
        let dd = ty_dirty_dir(a);
        let p_bo = ty_pair(a, bs, opt_ino);
        let disk = ty_posix_disk(a);
        let vd = a.mk_fvar(0, disk);
        let vod = a.mk_fvar(1, nat);
        let von = a.mk_fvar(2, bs);
        let vnd = a.mk_fvar(3, nat);
        let vnn = a.mk_fvar(4, bs);
        let vk = a.mk_fvar(5, dk);
        let ok = mk_pair(a, nat, bs, vod, von);
        let nk = mk_pair(a, nat, bs, vnd, vnn);
        let de = mk_disk_dir_entries(a, vd);
        let src = a.mk_app(de, ok);
        let de_new = mk_lam(
            a,
            5,
            dk,
            mk_c_cond(
                a,
                opt_ino,
                a.mk_eq_typed(dk, vk, nk),
                src,
                mk_c_cond(
                    a,
                    opt_ino,
                    a.mk_eq_typed(dk, vk, ok),
                    mk_none(a, nat),
                    a.mk_app(de, vk),
                ),
            ),
        );
        let e_new = mk_pair(a, nat, p_bo, vnd, mk_pair(a, bs, opt_ino, vnn, src));
        let e_old = mk_pair(a, nat, p_bo, vod, mk_pair(a, bs, opt_ino, von, mk_none(a, nat)));
        let two = mk_cons(a, dd, e_new, mk_cons(a, dd, e_old, mk_nil(a, dd)));
        let dd_new = mk_append(a, dd, mk_disk_dirty_dirs(a, vd), two);
        let body = mk_posix_disk(
            a,
            mk_disk_inodes(a, vd),
            mk_disk_durable_inodes(a, vd),
            mk_disk_dirty_writes(a, vd),
            de_new,
            mk_disk_durable_dir(a, vd),
            dd_new,
            mk_disk_open_fds(a, vd),
            mk_disk_fault_log(a, vd),
        );
        Ok(mk_lam_many(
            a,
            &[(0, disk), (1, nat), (2, bs), (3, nat), (4, bs)],
            body,
        ))
    };
    let disk_rename_def = admit_def_const_safe(
        core,
        C_DISK_RENAME,
        0,
        register_posix_disk_sigs,
        disk_rename_rhs,
    )?;
    let disk_rename_unfold = admit_unfold_safe(
        core,
        C_DISK_RENAME,
        0,
        disk_rename_def,
        |a| vec![ty_posix_disk(a), ty_nat(a), ty_bytes(a), ty_nat(a), ty_bytes(a)],
        register_posix_disk_sigs,
        disk_rename_rhs,
    )?;

    // DISK_FSYNC_DIR d dir: commits dirty_dirs for `dir`, purges them, leaves dirty_writes & durable_inodes untouched!
    let disk_fsync_dir_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let bs = ty_bytes(a);
        let opt_ino = ty_option(a, nat);
        let p_bo = ty_pair(a, bs, opt_ino);
        let dd = ty_dirty_dir(a);
        let disk = ty_posix_disk(a);
        let vd = a.mk_fvar(0, disk);
        let vdir = a.mk_fvar(1, nat);
        let ve = a.mk_fvar(2, dd);
        let is_dir = mk_lam(a, 2, dd, a.mk_eq_typed(nat, mk_fst(a, nat, p_bo, ve), vdir));
        let not_dir = mk_lam(a, 2, dd, mk_c_not(a, a.mk_eq_typed(nat, mk_fst(a, nat, p_bo, ve), vdir)));
        let dd_cur = mk_disk_dirty_dirs(a, vd);
        let to_commit = mk_list_filter(a, dd, is_dir, dd_cur);
        let remaining = mk_list_filter(a, dd, not_dir, dd_cur);
        let dur_new = mk_apply_dir_list(a, mk_disk_durable_dir(a, vd), to_commit);
        let body = mk_posix_disk(
            a,
            mk_disk_inodes(a, vd),
            mk_disk_durable_inodes(a, vd),
            mk_disk_dirty_writes(a, vd),
            mk_disk_dir_entries(a, vd),
            dur_new,
            remaining,
            mk_disk_open_fds(a, vd),
            mk_disk_fault_log(a, vd),
        );
        Ok(mk_lam_many(a, &[(0, disk), (1, nat)], body))
    };
    let disk_fsync_dir_def = admit_def_const_safe(
        core,
        C_DISK_FSYNC_DIR,
        0,
        register_posix_disk_sigs,
        disk_fsync_dir_rhs,
    )?;
    let disk_fsync_dir_unfold = admit_unfold_safe(
        core,
        C_DISK_FSYNC_DIR,
        0,
        disk_fsync_dir_def,
        |a| vec![ty_posix_disk(a), ty_nat(a)],
        register_posix_disk_sigs,
        disk_fsync_dir_rhs,
    )?;

    let disk_log_fault_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let disk = ty_posix_disk(a);
        let fe = ty_fail_event(a);
        let vd = a.mk_fvar(0, disk);
        let vev = a.mk_fvar(1, fe);
        let fl_new = mk_cons(a, fe, vev, mk_disk_fault_log(a, vd));
        let body = mk_posix_disk(
            a,
            mk_disk_inodes(a, vd),
            mk_disk_durable_inodes(a, vd),
            mk_disk_dirty_writes(a, vd),
            mk_disk_dir_entries(a, vd),
            mk_disk_durable_dir(a, vd),
            mk_disk_dirty_dirs(a, vd),
            mk_disk_open_fds(a, vd),
            fl_new,
        );
        Ok(mk_lam_many(a, &[(0, disk), (1, fe)], body))
    };
    let disk_log_fault_def = admit_def_const_safe(
        core,
        C_DISK_LOG_FAULT,
        0,
        register_posix_disk_sigs,
        disk_log_fault_rhs,
    )?;
    let disk_log_fault_unfold = admit_unfold_safe(
        core,
        C_DISK_LOG_FAULT,
        0,
        disk_log_fault_def,
        |a| vec![ty_posix_disk(a), ty_fail_event(a)],
        register_posix_disk_sigs,
        disk_log_fault_rhs,
    )?;

    // Spontaneous volatile flush (arbitrary subset & order of dirty_writes)
    let spont_flush_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let disk = ty_posix_disk(a);
        let dw = ty_dirty_write(a);
        let dwl = ty_list(a, dw);
        let vd = a.mk_fvar(0, disk);
        let vd2 = a.mk_fvar(1, disk);
        let vws = a.mk_fvar(2, dwl);
        let vw = a.mk_fvar(3, dw);
        let sub = mk_subset_reorder(a, dw, vws, mk_disk_dirty_writes(a, vd));
        let not_in = mk_lam(a, 3, dw, mk_c_not(a, mk_list_mem(a, dw, vw, vws)));
        let rem = mk_list_filter(a, dw, not_in, mk_disk_dirty_writes(a, vd));
        let dur_new = mk_apply_write_list(a, mk_disk_durable_inodes(a, vd), vws);
        let d_next = mk_posix_disk(
            a,
            mk_disk_inodes(a, vd),
            dur_new,
            rem,
            mk_disk_dir_entries(a, vd),
            mk_disk_durable_dir(a, vd),
            mk_disk_dirty_dirs(a, vd),
            mk_disk_open_fds(a, vd),
            mk_disk_fault_log(a, vd),
        );
        let eq = a.mk_eq_typed(disk, vd2, d_next);
        let body = mk_c_exists(a, 2, dwl, mk_c_and(a, sub, eq));
        Ok(mk_lam_many(a, &[(0, disk), (1, disk)], body))
    };
    let spontaneous_flush_rel_def = admit_def_const_safe(
        core,
        C_SPONTANEOUS_FLUSH_REL,
        0,
        register_posix_disk_sigs,
        spont_flush_rhs,
    )?;
    let spontaneous_flush_rel_unfold = admit_unfold_safe(
        core,
        C_SPONTANEOUS_FLUSH_REL,
        0,
        spontaneous_flush_rel_def,
        |a| vec![ty_posix_disk(a), ty_posix_disk(a)],
        register_posix_disk_sigs,
        spont_flush_rhs,
    )?;

    // CRASH_STEP d sched:
    //   F = filter (λw. MEM w (dirty_writes d)) (sched_writes sched)
    //   dur_inodes' = apply_lying_corrupt sched (apply_crash_writes sched (durable_inodes d) F)
    //   D = filter (λe. MEM e (dirty_dirs d)) (sched_dirs sched)
    //   dur_dir' = apply_dir_list (durable_dir d) D
    //   resets inodes := dur_inodes', dir_entries := dur_dir', dirty_writes := [], dirty_dirs := [], open_fds := λ_. NONE
    let crash_step_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let u32_t = ty_bv32(a);
        let fdt = ty_fd_target(a);
        let disk = ty_posix_disk(a);
        let sc = ty_crash_sched(a);
        let dw = ty_dirty_write(a);
        let dd = ty_dirty_dir(a);
        let vd = a.mk_fvar(0, disk);
        let vs = a.mk_fvar(1, sc);
        let vw = a.mk_fvar(2, dw);
        let ve = a.mk_fvar(3, dd);
        let in_dw = mk_lam(a, 2, dw, mk_list_mem(a, dw, vw, mk_disk_dirty_writes(a, vd)));
        let f_writes = mk_list_filter(a, dw, in_dw, mk_sched_writes(a, vs));
        let dur_inodes_1 = mk_apply_crash_writes(a, vs, mk_disk_durable_inodes(a, vd), f_writes);
        let dur_inodes_2 = mk_apply_lying_corrupt(a, vs, dur_inodes_1);
        let in_dd = mk_lam(a, 3, dd, mk_list_mem(a, dd, ve, mk_disk_dirty_dirs(a, vd)));
        let d_dirs = mk_list_filter(a, dd, in_dd, mk_sched_dirs(a, vs));
        let dur_dir_1 = mk_apply_dir_list(a, mk_disk_durable_dir(a, vd), d_dirs);
        let empty_fds = a.mk_abs(u32_t, mk_none(a, fdt));
        let body = mk_posix_disk(
            a,
            dur_inodes_2,
            dur_inodes_2,
            mk_nil(a, dw),
            dur_dir_1,
            dur_dir_1,
            mk_nil(a, dd),
            empty_fds,
            mk_disk_fault_log(a, vd),
        );
        Ok(mk_lam_many(a, &[(0, disk), (1, sc)], body))
    };
    let crash_step_def = admit_def_const_safe(
        core,
        C_CRASH_STEP,
        0,
        register_posix_disk_sigs,
        crash_step_rhs,
    )?;
    let crash_step_unfold = admit_unfold_safe(
        core,
        C_CRASH_STEP,
        0,
        crash_step_def,
        |a| vec![ty_posix_disk(a), ty_crash_sched(a)],
        register_posix_disk_sigs,
        crash_step_rhs,
    )?;

    // C_POSIX_DISK_HANDLER op d d': relational transition system combining all 8 operations
    let handler_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let u32_t = ty_bv32(a);
        let bs = ty_bytes(a);
        let s4k = ty_sector4k(a);
        let fe = ty_fail_event(a);
        let disk = ty_posix_disk(a);
        let sc = ty_crash_sched(a);
        let optag = ty_disk_op_tag(a);
        let vop = a.mk_fvar(0, optag);
        let vd = a.mk_fvar(1, disk);
        let vd2 = a.mk_fvar(2, disk);

        let c_wr = {
            let vi = a.mk_fvar(3, nat);
            let vs = a.mk_fvar(4, nat);
            let vv = a.mk_fvar(5, s4k);
            let eq = a.mk_eq_typed(disk, vd2, mk_disk_write_sector(a, vd, vi, vs, vv));
            let ex = mk_c_exists(a, 3, nat, mk_c_exists(a, 4, nat, mk_c_exists(a, 5, s4k, eq)));
            mk_c_and(a, a.mk_eq_typed(optag, vop, a.mk_const0(C_OP_FS_WRITE)), ex)
        };
        let c_sp = mk_c_and(
            a,
            a.mk_eq_typed(optag, vop, a.mk_const0(C_OP_SPONT_FLUSH)),
            mk_spontaneous_flush_rel(a, vd, vd2),
        );
        let c_ff = {
            let vi = a.mk_fvar(3, nat);
            let eq = a.mk_eq_typed(disk, vd2, mk_disk_fsync_file(a, vd, vi));
            mk_c_and(
                a,
                a.mk_eq_typed(optag, vop, a.mk_const0(C_OP_FS_FSYNC_FILE)),
                mk_c_exists(a, 3, nat, eq),
            )
        };
        let c_cl = {
            let vf = a.mk_fvar(3, u32_t);
            let eq = a.mk_eq_typed(disk, vd2, mk_disk_close_fd(a, vd, vf));
            mk_c_and(
                a,
                a.mk_eq_typed(optag, vop, a.mk_const0(C_OP_FS_CLOSE)),
                mk_c_exists(a, 3, u32_t, eq),
            )
        };
        let c_rn = {
            let v1 = a.mk_fvar(3, nat);
            let v2 = a.mk_fvar(4, bs);
            let v3 = a.mk_fvar(5, nat);
            let v4 = a.mk_fvar(6, bs);
            let eq = a.mk_eq_typed(disk, vd2, mk_disk_rename(a, vd, v1, v2, v3, v4));
            let ex = mk_c_exists(
                a,
                3,
                nat,
                mk_c_exists(a, 4, bs, mk_c_exists(a, 5, nat, mk_c_exists(a, 6, bs, eq))),
            );
            mk_c_and(a, a.mk_eq_typed(optag, vop, a.mk_const0(C_OP_FS_RENAME)), ex)
        };
        let c_fd = {
            let vi = a.mk_fvar(3, nat);
            let eq = a.mk_eq_typed(disk, vd2, mk_disk_fsync_dir(a, vd, vi));
            mk_c_and(
                a,
                a.mk_eq_typed(optag, vop, a.mk_const0(C_OP_FS_FSYNC_DIR)),
                mk_c_exists(a, 3, nat, eq),
            )
        };
        let c_lf = {
            let vev = a.mk_fvar(3, fe);
            let eq = a.mk_eq_typed(disk, vd2, mk_disk_log_fault(a, vd, vev));
            mk_c_and(
                a,
                a.mk_eq_typed(optag, vop, a.mk_const0(C_OP_LOG_FAULT)),
                mk_c_exists(a, 3, fe, eq),
            )
        };
        let c_cr = {
            let vsc = a.mk_fvar(3, sc);
            let eq = a.mk_eq_typed(disk, vd2, mk_crash_step(a, vd, vsc));
            mk_c_and(
                a,
                a.mk_eq_typed(optag, vop, a.mk_const0(C_OP_CRASH)),
                mk_c_exists(a, 3, sc, eq),
            )
        };
        let body = mk_c_or(
            a,
            c_wr,
            mk_c_or(
                a,
                c_sp,
                mk_c_or(
                    a,
                    c_ff,
                    mk_c_or(
                        a,
                        c_cl,
                        mk_c_or(a, c_rn, mk_c_or(a, c_fd, mk_c_or(a, c_lf, c_cr))),
                    ),
                ),
            ),
        );
        Ok(mk_lam_many(a, &[(0, optag), (1, disk), (2, disk)], body))
    };
    let posix_disk_handler_def = admit_def_const_safe(
        core,
        C_POSIX_DISK_HANDLER,
        0,
        register_posix_disk_sigs,
        handler_rhs,
    )?;
    let posix_disk_handler_unfold = admit_unfold_safe(
        core,
        C_POSIX_DISK_HANDLER,
        0,
        posix_disk_handler_def,
        |a| vec![ty_disk_op_tag(a), ty_posix_disk(a), ty_posix_disk(a)],
        register_posix_disk_sigs,
        handler_rhs,
    )?;

    // Helper for PosixDisk field types
    let disk_field_tys = |a: &mut HolArena| -> Vec<TypeId> {
        let imap = ty_inode_map(a);
        let dw = ty_dirty_write(a);
        let dmap = ty_dir_map(a);
        let dd = ty_dirty_dir(a);
        let fdmap = ty_fd_map(a);
        let fe = ty_fail_event(a);
        vec![
            imap,
            imap,
            ty_list(a, dw),
            dmap,
            dmap,
            ty_list(a, dd),
            fdmap,
            ty_list(a, fe),
        ]
    };

    // 8. Isolation laws: fsync_file leaves dirty_dirs & durable_dir untouched; clears inode's dirty_writes;
    //    fsync_dir leaves dirty_writes & durable_inodes untouched.
    let fsync_file_preserves_dirty_dirs = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let s4k = ty_sector4k(cp.arena_mut());
        let p_ns = ty_pair(cp.arena_mut(), nat, s4k);
        let disk = ty_posix_disk(cp.arena_mut());
        let dw = ty_dirty_write(cp.arena_mut());
        let vd = cp.arena_mut().mk_fvar(0, disk);
        let vino = cp.arena_mut().mk_fvar(1, nat);
        let vw = cp.arena_mut().mk_fvar(2, dw);
        let is_ino = mk_lam(cp.arena_mut(), 2, dw, cp.arena_mut().mk_eq_typed(nat, mk_fst(cp.arena_mut(), nat, p_ns, vw), vino));
        let not_ino = mk_lam(cp.arena_mut(), 2, dw, mk_c_not(cp.arena_mut(), cp.arena_mut().mk_eq_typed(nat, mk_fst(cp.arena_mut(), nat, p_ns, vw), vino)));
        let dw_cur = mk_disk_dirty_writes(cp.arena_mut(), vd);
        let vals = [
            mk_disk_inodes(cp.arena_mut(), vd),
            mk_apply_write_list(cp.arena_mut(), mk_disk_durable_inodes(cp.arena_mut(), vd), mk_list_filter(cp.arena_mut(), dw, is_ino, dw_cur)),
            mk_list_filter(cp.arena_mut(), dw, not_ino, dw_cur),
            mk_disk_dir_entries(cp.arena_mut(), vd),
            mk_disk_durable_dir(cp.arena_mut(), vd),
            mk_disk_dirty_dirs(cp.arena_mut(), vd),
            mk_disk_open_fds(cp.arena_mut(), vd),
            mk_disk_fault_log(cp.arena_mut(), vd),
        ];
        let mk_d = mk_posix_disk(cp.arena_mut(), vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], vals[6], vals[7]);
        let unf_s = cp.arena_mut().mk_eq_typed(disk, mk_disk_fsync_file(cp.arena_mut(), vd, vino), mk_d);
        let u = cp.ref_thm(disk_fsync_file_unfold, unf_s);
        let dd_c = cp.arena_mut().mk_const0(C_DISK_DIRTY_DIRS);
        let s1 = cp.app_eq(dd_c, u)?;
        let ftys = disk_field_tys(cp.arena_mut());
        let s2 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 5, C_MK_POSIX_DISK, C_DISK_DIRTY_DIRS, &ftys, &vals)?;
        cp.trans(s1, s2)
    })?;

    let fsync_file_preserves_durable_dir = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let s4k = ty_sector4k(cp.arena_mut());
        let p_ns = ty_pair(cp.arena_mut(), nat, s4k);
        let disk = ty_posix_disk(cp.arena_mut());
        let dw = ty_dirty_write(cp.arena_mut());
        let vd = cp.arena_mut().mk_fvar(0, disk);
        let vino = cp.arena_mut().mk_fvar(1, nat);
        let vw = cp.arena_mut().mk_fvar(2, dw);
        let is_ino = mk_lam(cp.arena_mut(), 2, dw, cp.arena_mut().mk_eq_typed(nat, mk_fst(cp.arena_mut(), nat, p_ns, vw), vino));
        let not_ino = mk_lam(cp.arena_mut(), 2, dw, mk_c_not(cp.arena_mut(), cp.arena_mut().mk_eq_typed(nat, mk_fst(cp.arena_mut(), nat, p_ns, vw), vino)));
        let dw_cur = mk_disk_dirty_writes(cp.arena_mut(), vd);
        let vals = [
            mk_disk_inodes(cp.arena_mut(), vd),
            mk_apply_write_list(cp.arena_mut(), mk_disk_durable_inodes(cp.arena_mut(), vd), mk_list_filter(cp.arena_mut(), dw, is_ino, dw_cur)),
            mk_list_filter(cp.arena_mut(), dw, not_ino, dw_cur),
            mk_disk_dir_entries(cp.arena_mut(), vd),
            mk_disk_durable_dir(cp.arena_mut(), vd),
            mk_disk_dirty_dirs(cp.arena_mut(), vd),
            mk_disk_open_fds(cp.arena_mut(), vd),
            mk_disk_fault_log(cp.arena_mut(), vd),
        ];
        let mk_d = mk_posix_disk(cp.arena_mut(), vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], vals[6], vals[7]);
        let unf_s = cp.arena_mut().mk_eq_typed(disk, mk_disk_fsync_file(cp.arena_mut(), vd, vino), mk_d);
        let u = cp.ref_thm(disk_fsync_file_unfold, unf_s);
        let dd_c = cp.arena_mut().mk_const0(C_DISK_DURABLE_DIR);
        let s1 = cp.app_eq(dd_c, u)?;
        let ftys = disk_field_tys(cp.arena_mut());
        let s2 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 4, C_MK_POSIX_DISK, C_DISK_DURABLE_DIR, &ftys, &vals)?;
        cp.trans(s1, s2)
    })?;

    let fsync_file_clears_inode_dirty = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let s4k = ty_sector4k(cp.arena_mut());
        let p_ns = ty_pair(cp.arena_mut(), nat, s4k);
        let disk = ty_posix_disk(cp.arena_mut());
        let dw = ty_dirty_write(cp.arena_mut());
        let dwl = ty_list(cp.arena_mut(), dw);
        let vd = cp.arena_mut().mk_fvar(0, disk);
        let vino = cp.arena_mut().mk_fvar(1, nat);
        let vw = cp.arena_mut().mk_fvar(2, dw);
        let vz = cp.arena_mut().mk_fvar(3, dw);
        let is_ino = mk_lam(cp.arena_mut(), 2, dw, cp.arena_mut().mk_eq_typed(nat, mk_fst(cp.arena_mut(), nat, p_ns, vw), vino));
        let not_ino = mk_lam(cp.arena_mut(), 2, dw, mk_c_not(cp.arena_mut(), cp.arena_mut().mk_eq_typed(nat, mk_fst(cp.arena_mut(), nat, p_ns, vw), vino)));
        let dw_cur = mk_disk_dirty_writes(cp.arena_mut(), vd);
        let rem = mk_list_filter(cp.arena_mut(), dw, not_ino, dw_cur);
        let vals = [
            mk_disk_inodes(cp.arena_mut(), vd),
            mk_apply_write_list(cp.arena_mut(), mk_disk_durable_inodes(cp.arena_mut(), vd), mk_list_filter(cp.arena_mut(), dw, is_ino, dw_cur)),
            rem,
            mk_disk_dir_entries(cp.arena_mut(), vd),
            mk_disk_durable_dir(cp.arena_mut(), vd),
            mk_disk_dirty_dirs(cp.arena_mut(), vd),
            mk_disk_open_fds(cp.arena_mut(), vd),
            mk_disk_fault_log(cp.arena_mut(), vd),
        ];
        let mk_d = mk_posix_disk(cp.arena_mut(), vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], vals[6], vals[7]);
        let unf_s = cp.arena_mut().mk_eq_typed(disk, mk_disk_fsync_file(cp.arena_mut(), vd, vino), mk_d);
        let u = cp.ref_thm(disk_fsync_file_unfold, unf_s);
        let dw_c = cp.arena_mut().mk_const0(C_DISK_DIRTY_WRITES);
        let s1 = cp.app_eq(dw_c, u)?;
        let ftys = disk_field_tys(cp.arena_mut());
        let s2 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 2, C_MK_POSIX_DISK, C_DISK_DIRTY_WRITES, &ftys, &vals)?;
        let dw_eq = cp.trans(s1, s2)?; // dirty_writes (fsync_file d ino) = filter not_ino (dirty_writes d)

        let hyp = mk_list_mem(cp.arena_mut(), dw, vz, mk_disk_dirty_writes(cp.arena_mut(), mk_disk_fsync_file(cp.arena_mut(), vd, vino)));
        let h = cp.assume(hyp);
        let mem_z = {
            let c = cp.arena_mut().mk_const(C_LIST_MEM, vec![dw]);
            cp.arena_mut().mk_app(c, vz)
        };
        let eq_m = cp.app_eq(mem_z, dw_eq)?;
        let m_rem = cp.eq_mp(eq_m, h)?;
        let fm_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let l0 = ty_list(cp.arena_mut(), tv0);
            let pty = cp.arena_mut().ty_fun(tv0, b);
            let zp = cp.arena_mut().mk_fvar(0, pty);
            let zx = cp.arena_mut().mk_fvar(1, tv0);
            let zxs = cp.arena_mut().mk_fvar(2, l0);
            let lhs = mk_list_mem(cp.arena_mut(), tv0, zx, mk_list_filter(cp.arena_mut(), tv0, zp, zxs));
            let rhs = mk_c_and(cp.arena_mut(), cp.arena_mut().mk_app(zp, zx), mk_list_mem(cp.arena_mut(), tv0, zx, zxs));
            cp.arena_mut().mk_eq_typed(b, lhs, rhs)
        };
        let pty_dw = cp.arena_mut().ty_fun(dw, b);
        let fm = cp.use_lemma(
            lc.list_filter_mem,
            fm_s,
            vec![(0, dw)],
            vec![(0, pty_dw, not_ino), (1, dw, vz), (2, dwl, dw_cur)],
        )?;
        let conj = cp.eq_mp(fm, m_rem)?;
        let p_vz = cp.conj_l(l, conj)?;
        let b_p = cp.beta(not_ino, vz)?;
        let neq = cp.eq_mp(b_p, p_vz)?;
        cp.disch(l, hyp, neq)
    })?;

    let fsync_dir_preserves_dirty_writes = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let opt_ino = ty_option(cp.arena_mut(), nat);
        let p_bo = ty_pair(cp.arena_mut(), bs, opt_ino);
        let dd = ty_dirty_dir(cp.arena_mut());
        let disk = ty_posix_disk(cp.arena_mut());
        let vd = cp.arena_mut().mk_fvar(0, disk);
        let vdir = cp.arena_mut().mk_fvar(1, nat);
        let ve = cp.arena_mut().mk_fvar(2, dd);
        let is_dir = mk_lam(cp.arena_mut(), 2, dd, cp.arena_mut().mk_eq_typed(nat, mk_fst(cp.arena_mut(), nat, p_bo, ve), vdir));
        let not_dir = mk_lam(cp.arena_mut(), 2, dd, mk_c_not(cp.arena_mut(), cp.arena_mut().mk_eq_typed(nat, mk_fst(cp.arena_mut(), nat, p_bo, ve), vdir)));
        let dd_cur = mk_disk_dirty_dirs(cp.arena_mut(), vd);
        let vals = [
            mk_disk_inodes(cp.arena_mut(), vd),
            mk_disk_durable_inodes(cp.arena_mut(), vd),
            mk_disk_dirty_writes(cp.arena_mut(), vd),
            mk_disk_dir_entries(cp.arena_mut(), vd),
            mk_apply_dir_list(cp.arena_mut(), mk_disk_durable_dir(cp.arena_mut(), vd), mk_list_filter(cp.arena_mut(), dd, is_dir, dd_cur)),
            mk_list_filter(cp.arena_mut(), dd, not_dir, dd_cur),
            mk_disk_open_fds(cp.arena_mut(), vd),
            mk_disk_fault_log(cp.arena_mut(), vd),
        ];
        let mk_d = mk_posix_disk(cp.arena_mut(), vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], vals[6], vals[7]);
        let unf_s = cp.arena_mut().mk_eq_typed(disk, mk_disk_fsync_dir(cp.arena_mut(), vd, vdir), mk_d);
        let u = cp.ref_thm(disk_fsync_dir_unfold, unf_s);
        let dw_c = cp.arena_mut().mk_const0(C_DISK_DIRTY_WRITES);
        let s1 = cp.app_eq(dw_c, u)?;
        let ftys = disk_field_tys(cp.arena_mut());
        let s2 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 2, C_MK_POSIX_DISK, C_DISK_DIRTY_WRITES, &ftys, &vals)?;
        cp.trans(s1, s2)
    })?;

    let fsync_dir_preserves_durable_inodes =
        admit_factored_thm(core, register_posix_disk_sigs, |cp| {
            let nat = ty_nat(cp.arena_mut());
            let bs = ty_bytes(cp.arena_mut());
            let opt_ino = ty_option(cp.arena_mut(), nat);
            let p_bo = ty_pair(cp.arena_mut(), bs, opt_ino);
            let dd = ty_dirty_dir(cp.arena_mut());
            let disk = ty_posix_disk(cp.arena_mut());
            let vd = cp.arena_mut().mk_fvar(0, disk);
            let vdir = cp.arena_mut().mk_fvar(1, nat);
            let ve = cp.arena_mut().mk_fvar(2, dd);
            let is_dir = mk_lam(cp.arena_mut(), 2, dd, cp.arena_mut().mk_eq_typed(nat, mk_fst(cp.arena_mut(), nat, p_bo, ve), vdir));
            let not_dir = mk_lam(cp.arena_mut(), 2, dd, mk_c_not(cp.arena_mut(), cp.arena_mut().mk_eq_typed(nat, mk_fst(cp.arena_mut(), nat, p_bo, ve), vdir)));
            let dd_cur = mk_disk_dirty_dirs(cp.arena_mut(), vd);
            let vals = [
                mk_disk_inodes(cp.arena_mut(), vd),
                mk_disk_durable_inodes(cp.arena_mut(), vd),
                mk_disk_dirty_writes(cp.arena_mut(), vd),
                mk_disk_dir_entries(cp.arena_mut(), vd),
                mk_apply_dir_list(cp.arena_mut(), mk_disk_durable_dir(cp.arena_mut(), vd), mk_list_filter(cp.arena_mut(), dd, is_dir, dd_cur)),
                mk_list_filter(cp.arena_mut(), dd, not_dir, dd_cur),
                mk_disk_open_fds(cp.arena_mut(), vd),
                mk_disk_fault_log(cp.arena_mut(), vd),
            ];
            let mk_d = mk_posix_disk(cp.arena_mut(), vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], vals[6], vals[7]);
            let unf_s = cp.arena_mut().mk_eq_typed(disk, mk_disk_fsync_dir(cp.arena_mut(), vd, vdir), mk_d);
            let u = cp.ref_thm(disk_fsync_dir_unfold, unf_s);
            let di_c = cp.arena_mut().mk_const0(C_DISK_DURABLE_INODES);
            let s1 = cp.app_eq(di_c, u)?;
            let ftys = disk_field_tys(cp.arena_mut());
            let s2 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 1, C_MK_POSIX_DISK, C_DISK_DURABLE_INODES, &ftys, &vals)?;
            cp.trans(s1, s2)
        })?;

    // 9. Crash-step clean-inode & clean-dir preservation laws:
    // HONEST_DRIVE sched ==> (∀w. MEM w (dirty_writes d) ==> ¬(FST w = ino))
    //   ==> durable_inodes (crash_step d sched) ino = durable_inodes d ino
    let crash_step_honest_preserves_clean_inode =
        admit_factored_thm(core, register_posix_disk_sigs, |cp| {
            let b = cp.arena().ty_bool();
            let nat = ty_nat(cp.arena_mut());
            let u32_t = ty_bv32(cp.arena_mut());
            let s4k = ty_sector4k(cp.arena_mut());
            let fdt = ty_fd_target(cp.arena_mut());
            let p_ns = ty_pair(cp.arena_mut(), nat, s4k);
            let disk = ty_posix_disk(cp.arena_mut());
            let sc = ty_crash_sched(cp.arena_mut());
            let imap = ty_inode_map(cp.arena_mut());
            let dw = ty_dirty_write(cp.arena_mut());
            let dwl = ty_list(cp.arena_mut(), dw);
            let dd = ty_dirty_dir(cp.arena_mut());
            let vd = cp.arena_mut().mk_fvar(0, disk);
            let vs = cp.arena_mut().mk_fvar(1, sc);
            let vino = cp.arena_mut().mk_fvar(2, nat);
            let vw = cp.arena_mut().mk_fvar(3, dw);
            let ve = cp.arena_mut().mk_fvar(4, dd);

            let h_honest_tm = mk_honest_drive(cp.arena_mut(), vs);
            let h_clean_tm = mk_c_forall(
                cp.arena_mut(),
                3,
                dw,
                mk_c_imp(
                    cp.arena_mut(),
                    mk_list_mem(cp.arena_mut(), dw, vw, mk_disk_dirty_writes(cp.arena_mut(), vd)),
                    mk_c_not(cp.arena_mut(), cp.arena_mut().mk_eq_typed(nat, mk_fst(cp.arena_mut(), nat, p_ns, vw), vino)),
                ),
            );
            let h_hon = cp.assume(h_honest_tm);
            let h_cln = cp.assume(h_clean_tm);

            let in_dw = mk_lam(cp.arena_mut(), 3, dw, mk_list_mem(cp.arena_mut(), dw, vw, mk_disk_dirty_writes(cp.arena_mut(), vd)));
            let f_writes = mk_list_filter(cp.arena_mut(), dw, in_dw, mk_sched_writes(cp.arena_mut(), vs));
            let dur_inodes_1 = mk_apply_crash_writes(cp.arena_mut(), vs, mk_disk_durable_inodes(cp.arena_mut(), vd), f_writes);
            let dur_inodes_2 = mk_apply_lying_corrupt(cp.arena_mut(), vs, dur_inodes_1);
            let in_dd = mk_lam(cp.arena_mut(), 4, dd, mk_list_mem(cp.arena_mut(), dd, ve, mk_disk_dirty_dirs(cp.arena_mut(), vd)));
            let d_dirs = mk_list_filter(cp.arena_mut(), dd, in_dd, mk_sched_dirs(cp.arena_mut(), vs));
            let dur_dir_1 = mk_apply_dir_list(cp.arena_mut(), mk_disk_durable_dir(cp.arena_mut(), vd), d_dirs);
            let empty_fds = cp.arena_mut().mk_abs(u32_t, mk_none(cp.arena_mut(), fdt));
            let vals = [
                dur_inodes_2,
                dur_inodes_2,
                mk_nil(cp.arena_mut(), dw),
                dur_dir_1,
                dur_dir_1,
                mk_nil(cp.arena_mut(), dd),
                empty_fds,
                mk_disk_fault_log(cp.arena_mut(), vd),
            ];
            let mk_c = mk_posix_disk(cp.arena_mut(), vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], vals[6], vals[7]);
            let cs_s = cp.arena_mut().mk_eq_typed(disk, mk_crash_step(cp.arena_mut(), vd, vs), mk_c);
            let u = cp.ref_thm(crash_step_unfold, cs_s);
            let di_c = cp.arena_mut().mk_const0(C_DISK_DURABLE_INODES);
            let s1 = cp.app_eq(di_c, u)?;
            let ftys = disk_field_tys(cp.arena_mut());
            let s2 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 1, C_MK_POSIX_DISK, C_DISK_DURABLE_INODES, &ftys, &vals)?;
            let dur_eq = cp.trans(s1, s2)?; // durable_inodes (crash_step d sched) = dur_inodes_2

            // Remove apply_lying_corrupt via apply_lying_corrupt_honest
            let alch_s = {
                let zs = cp.arena_mut().mk_fvar(0, sc);
                let zm = cp.arena_mut().mk_fvar(1, imap);
                mk_c_imp(
                    cp.arena_mut(),
                    mk_honest_drive(cp.arena_mut(), zs),
                    cp.arena_mut().mk_eq_typed(imap, mk_apply_lying_corrupt(cp.arena_mut(), zs, zm), zm),
                )
            };
            let alch = cp.use_lemma(
                apply_lying_corrupt_honest,
                alch_s,
                vec![],
                vec![(0, sc, vs), (1, imap, dur_inodes_1)],
            )?;
            let s3 = cp.mp(l, alch, h_hon)?;
            let dur_eq2 = cp.trans(dur_eq, s3)?;
            let r_ino = cp.refl(vino)?;
            let s4 = cp.mk_comb(dur_eq2, r_ino)?;

            // Show ∀w. MEM w f_writes ==> ¬(FST w = vino)
            let hyp_fw = {
                let m_fw = mk_list_mem(cp.arena_mut(), dw, vw, f_writes);
                let h_m = cp.assume(m_fw);
                let fm_s = {
                    let tv0 = cp.arena_mut().ty_var(0);
                    let l0 = ty_list(cp.arena_mut(), tv0);
                    let pty = cp.arena_mut().ty_fun(tv0, b);
                    let zp = cp.arena_mut().mk_fvar(0, pty);
                    let zx = cp.arena_mut().mk_fvar(1, tv0);
                    let zxs = cp.arena_mut().mk_fvar(2, l0);
                    let lhs = mk_list_mem(cp.arena_mut(), tv0, zx, mk_list_filter(cp.arena_mut(), tv0, zp, zxs));
                    let rhs = mk_c_and(cp.arena_mut(), cp.arena_mut().mk_app(zp, zx), mk_list_mem(cp.arena_mut(), tv0, zx, zxs));
                    cp.arena_mut().mk_eq_typed(b, lhs, rhs)
                };
                let pty_dw = cp.arena_mut().ty_fun(dw, b);
                let fm = cp.use_lemma(
                    lc.list_filter_mem,
                    fm_s,
                    vec![(0, dw)],
                    vec![(0, pty_dw, in_dw), (1, dw, vw), (2, dwl, mk_sched_writes(cp.arena_mut(), vs))],
                )?;
                let cj = cp.eq_mp(fm, h_m)?;
                let in_dw_w = cp.conj_l(l, cj)?;
                let b_w = cp.beta(in_dw, vw)?;
                let m_dw = cp.eq_mp(b_w, in_dw_w)?;
                let cln_w = cp.forall_elim(l, h_cln, vw)?;
                let neq = cp.mp(l, cln_w, m_dw)?;
                let imp = cp.disch(l, m_fw, neq)?;
                cp.forall_intro(l, 3, dw, imp)?
            };
            let acpo_s = {
                let ls4k = ty_list(cp.arena_mut(), s4k);
                let zws = cp.arena_mut().mk_fvar(0, dwl);
                let zs = cp.arena_mut().mk_fvar(1, sc);
                let zm = cp.arena_mut().mk_fvar(2, imap);
                let zj = cp.arena_mut().mk_fvar(3, nat);
                let zw = cp.arena_mut().mk_fvar(4, dw);
                let h = mk_c_forall(
                    cp.arena_mut(),
                    4,
                    dw,
                    mk_c_imp(
                        cp.arena_mut(),
                        mk_list_mem(cp.arena_mut(), dw, zw, zws),
                        mk_c_not(cp.arena_mut(), cp.arena_mut().mk_eq_typed(nat, mk_fst(cp.arena_mut(), nat, p_ns, zw), zj)),
                    ),
                );
                let eq = cp.arena_mut().mk_eq_typed(
                    ls4k,
                    cp.arena_mut().mk_app(mk_apply_crash_writes(cp.arena_mut(), zs, zm, zws), zj),
                    cp.arena_mut().mk_app(zm, zj),
                );
                mk_c_imp(cp.arena_mut(), h, eq)
            };
            let acpo = cp.use_lemma(
                apply_crash_writes_preserves_other,
                acpo_s,
                vec![],
                vec![
                    (0, dwl, f_writes),
                    (1, sc, vs),
                    (2, imap, mk_disk_durable_inodes(cp.arena_mut(), vd)),
                    (3, nat, vino),
                ],
            )?;
            let s5 = cp.mp(l, acpo, hyp_fw)?;
            let eq = cp.trans(s4, s5)?;
            cp.disch_many(l, &[h_honest_tm, h_clean_tm], eq)
        })?;

    // (∀e. MEM e (dirty_dirs d) ==> ¬(PAIR (FST e) (FST (SND e)) = k))
    //   ==> durable_dir (crash_step d sched) k = durable_dir d k
    let crash_step_honest_preserves_clean_dir =
        admit_factored_thm(core, register_posix_disk_sigs, |cp| {
            let b = cp.arena().ty_bool();
            let nat = ty_nat(cp.arena_mut());
            let u32_t = ty_bv32(cp.arena_mut());
            let bs = ty_bytes(cp.arena_mut());
            let opt_ino = ty_option(cp.arena_mut(), nat);
            let fdt = ty_fd_target(cp.arena_mut());
            let dk = ty_dir_key(cp.arena_mut());
            let dmap = ty_dir_map(cp.arena_mut());
            let p_bo = ty_pair(cp.arena_mut(), bs, opt_ino);
            let disk = ty_posix_disk(cp.arena_mut());
            let sc = ty_crash_sched(cp.arena_mut());
            let dw = ty_dirty_write(cp.arena_mut());
            let dd = ty_dirty_dir(cp.arena_mut());
            let ddl = ty_list(cp.arena_mut(), dd);
            let vd = cp.arena_mut().mk_fvar(0, disk);
            let vs = cp.arena_mut().mk_fvar(1, sc);
            let vk = cp.arena_mut().mk_fvar(2, dk);
            let vw = cp.arena_mut().mk_fvar(3, dw);
            let ve = cp.arena_mut().mk_fvar(4, dd);

            let mk_ekey = |a: &mut HolArena, e: TermId| -> TermId {
                let d = mk_fst(a, nat, p_bo, e);
                let n = mk_fst(a, bs, opt_ino, mk_snd(a, nat, p_bo, e));
                mk_pair(a, nat, bs, d, n)
            };
            let h_clean_tm = mk_c_forall(
                cp.arena_mut(),
                4,
                dd,
                mk_c_imp(
                    cp.arena_mut(),
                    mk_list_mem(cp.arena_mut(), dd, ve, mk_disk_dirty_dirs(cp.arena_mut(), vd)),
                    mk_c_not(cp.arena_mut(), cp.arena_mut().mk_eq_typed(dk, mk_ekey(cp.arena_mut(), ve), vk)),
                ),
            );
            let h_cln = cp.assume(h_clean_tm);

            let in_dw = mk_lam(cp.arena_mut(), 3, dw, mk_list_mem(cp.arena_mut(), dw, vw, mk_disk_dirty_writes(cp.arena_mut(), vd)));
            let f_writes = mk_list_filter(cp.arena_mut(), dw, in_dw, mk_sched_writes(cp.arena_mut(), vs));
            let dur_inodes_1 = mk_apply_crash_writes(cp.arena_mut(), vs, mk_disk_durable_inodes(cp.arena_mut(), vd), f_writes);
            let dur_inodes_2 = mk_apply_lying_corrupt(cp.arena_mut(), vs, dur_inodes_1);
            let in_dd = mk_lam(cp.arena_mut(), 4, dd, mk_list_mem(cp.arena_mut(), dd, ve, mk_disk_dirty_dirs(cp.arena_mut(), vd)));
            let d_dirs = mk_list_filter(cp.arena_mut(), dd, in_dd, mk_sched_dirs(cp.arena_mut(), vs));
            let dur_dir_1 = mk_apply_dir_list(cp.arena_mut(), mk_disk_durable_dir(cp.arena_mut(), vd), d_dirs);
            let empty_fds = cp.arena_mut().mk_abs(u32_t, mk_none(cp.arena_mut(), fdt));
            let vals = [
                dur_inodes_2,
                dur_inodes_2,
                mk_nil(cp.arena_mut(), dw),
                dur_dir_1,
                dur_dir_1,
                mk_nil(cp.arena_mut(), dd),
                empty_fds,
                mk_disk_fault_log(cp.arena_mut(), vd),
            ];
            let mk_c = mk_posix_disk(cp.arena_mut(), vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], vals[6], vals[7]);
            let cs_s = cp.arena_mut().mk_eq_typed(disk, mk_crash_step(cp.arena_mut(), vd, vs), mk_c);
            let u = cp.ref_thm(crash_step_unfold, cs_s);
            let dd_c = cp.arena_mut().mk_const0(C_DISK_DURABLE_DIR);
            let s1 = cp.app_eq(dd_c, u)?;
            let ftys = disk_field_tys(cp.arena_mut());
            let s2 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 4, C_MK_POSIX_DISK, C_DISK_DURABLE_DIR, &ftys, &vals)?;
            let dur_eq = cp.trans(s1, s2)?;
            let rk = cp.refl(vk)?;
            let s3 = cp.mk_comb(dur_eq, rk)?;

            let hyp_dd = {
                let m_dd = mk_list_mem(cp.arena_mut(), dd, ve, d_dirs);
                let h_m = cp.assume(m_dd);
                let fm_s = {
                    let tv0 = cp.arena_mut().ty_var(0);
                    let l0 = ty_list(cp.arena_mut(), tv0);
                    let pty = cp.arena_mut().ty_fun(tv0, b);
                    let zp = cp.arena_mut().mk_fvar(0, pty);
                    let zx = cp.arena_mut().mk_fvar(1, tv0);
                    let zxs = cp.arena_mut().mk_fvar(2, l0);
                    let lhs = mk_list_mem(cp.arena_mut(), tv0, zx, mk_list_filter(cp.arena_mut(), tv0, zp, zxs));
                    let rhs = mk_c_and(cp.arena_mut(), cp.arena_mut().mk_app(zp, zx), mk_list_mem(cp.arena_mut(), tv0, zx, zxs));
                    cp.arena_mut().mk_eq_typed(b, lhs, rhs)
                };
                let pty_dd = cp.arena_mut().ty_fun(dd, b);
                let fm = cp.use_lemma(
                    lc.list_filter_mem,
                    fm_s,
                    vec![(0, dd)],
                    vec![(0, pty_dd, in_dd), (1, dd, ve), (2, ddl, mk_sched_dirs(cp.arena_mut(), vs))],
                )?;
                let cj = cp.eq_mp(fm, h_m)?;
                let in_dd_e = cp.conj_l(l, cj)?;
                let b_e = cp.beta(in_dd, ve)?;
                let m_d = cp.eq_mp(b_e, in_dd_e)?;
                let cln_e = cp.forall_elim(l, h_cln, ve)?;
                let neq = cp.mp(l, cln_e, m_d)?;
                let imp = cp.disch(l, m_dd, neq)?;
                cp.forall_intro(l, 4, dd, imp)?
            };
            let adpo_s = {
                let zds = cp.arena_mut().mk_fvar(0, ddl);
                let zdm = cp.arena_mut().mk_fvar(1, dmap);
                let zk = cp.arena_mut().mk_fvar(2, dk);
                let ze = cp.arena_mut().mk_fvar(3, dd);
                let h = mk_c_forall(
                    cp.arena_mut(),
                    3,
                    dd,
                    mk_c_imp(
                        cp.arena_mut(),
                        mk_list_mem(cp.arena_mut(), dd, ze, zds),
                        mk_c_not(cp.arena_mut(), cp.arena_mut().mk_eq_typed(dk, mk_ekey(cp.arena_mut(), ze), zk)),
                    ),
                );
                let eq = cp.arena_mut().mk_eq_typed(
                    opt_ino,
                    cp.arena_mut().mk_app(mk_apply_dir_list(cp.arena_mut(), zdm, zds), zk),
                    cp.arena_mut().mk_app(zdm, zk),
                );
                mk_c_imp(cp.arena_mut(), h, eq)
            };
            let adpo = cp.use_lemma(
                apply_dir_list_preserves_other,
                adpo_s,
                vec![],
                vec![
                    (0, ddl, d_dirs),
                    (1, dmap, mk_disk_durable_dir(cp.arena_mut(), vd)),
                    (2, dk, vk),
                ],
            )?;
            let s4 = cp.mp(l, adpo, hyp_dd)?;
            let eq = cp.trans(s3, s4)?;
            cp.disch(l, h_clean_tm, eq)
        })?;

    Ok(TransitionsHashes {
        inode_map_set_def,
        inode_map_set_unfold,
        inode_map_tear_def,
        inode_map_tear_unfold,
        apply_write_list_def,
        apply_write_list_unfold,
        apply_write_list_nil,
        apply_write_list_cons,
        apply_write_list_preserves_other,
        apply_crash_writes_def,
        apply_crash_writes_unfold,
        apply_crash_writes_nil,
        apply_crash_writes_cons,
        apply_crash_writes_preserves_other,
        apply_lying_corrupt_def,
        apply_lying_corrupt_unfold,
        apply_lying_corrupt_honest,
        apply_dir_list_def,
        apply_dir_list_unfold,
        apply_dir_list_nil,
        apply_dir_list_cons,
        apply_dir_list_preserves_other,
        apply_dir_list_binary_choice,
        disk_write_sector_def,
        disk_write_sector_unfold,
        disk_fsync_file_def,
        disk_fsync_file_unfold,
        disk_close_fd_def,
        disk_close_fd_unfold,
        disk_rename_def,
        disk_rename_unfold,
        disk_fsync_dir_def,
        disk_fsync_dir_unfold,
        disk_log_fault_def,
        disk_log_fault_unfold,
        spontaneous_flush_rel_def,
        spontaneous_flush_rel_unfold,
        crash_step_def,
        crash_step_unfold,
        posix_disk_handler_def,
        posix_disk_handler_unfold,
        fsync_file_preserves_dirty_dirs,
        fsync_file_preserves_durable_dir,
        fsync_file_clears_inode_dirty,
        fsync_dir_preserves_dirty_writes,
        fsync_dir_preserves_durable_inodes,
        crash_step_honest_preserves_clean_inode,
        crash_step_honest_preserves_clean_dir,
    })
}

struct FramingHashes {
    tag_disk_blk_def: Hash,
    magic_wlog_def: Hash,
    magic_wlog_len: Hash,
    le4_to_bytes_def: Hash,
    le4_to_bytes_unfold: Hash,
    bytes_to_le4_def: Hash,
    bytes_to_le4_unfold: Hash,
    le4_bytes_roundtrip: Hash,
    le4_bytes_len: Hash,
    le8_to_bytes_def: Hash,
    le8_to_bytes_unfold: Hash,
    bytes_to_le8_def: Hash,
    bytes_to_le8_unfold: Hash,
    le8_bytes_roundtrip: Hash,
    le8_bytes_len: Hash,
    disk_blk_body_def: Hash,
    disk_blk_body_unfold: Hash,
    disk_blk_preimage_def: Hash,
    disk_blk_preimage_unfold: Hash,
    disk_blk_frame_def: Hash,
    disk_blk_frame_unfold: Hash,
    encode_disk_blk_def: Hash,
    encode_disk_blk_unfold: Hash,
    parse_disk_blk_def: Hash,
    parse_disk_blk_unfold: Hash,
    parse_disk_blk_frame: Hash,
    parse_disk_blk_nil: Hash,
    verify_disk_blk_def: Hash,
    verify_disk_blk_unfold: Hash,
    verify_disk_blk_encode: Hash,
    verify_disk_blk_corrupt_none: Hash,
    ev_missing_def: Hash,
    ev_empty_def: Hash,
    ev_corrupt_def: Hash,
    ev_wal_torn_def: Hash,
    ev_wal_seq_def: Hash,
    recovery_load_def: Hash,
    recovery_load_unfold: Hash,
    recovery_load_val_def: Hash,
    recovery_load_val_unfold: Hash,
    recovery_load_disk_def: Hash,
    recovery_load_disk_unfold: Hash,
    wal_scan_def: Hash,
    wal_scan_unfold: Hash,
    wal_scan_nil: Hash,
    wal_scan_cons: Hash,
    wal_recover_def: Hash,
    wal_recover_unfold: Hash,
}

fn admit_framing_and_recovery(
    core: &mut Core,
    bv: &BvTheoryHashes,
    lc: &ListCombHashes,
    ct: &CoreTypesHashes,
) -> Result<FramingHashes, CombError> {
    let pc = &bv.pc;
    let na = &pc.na;
    let nl = &na.nl;
    let l = &nl.logic;

    // 1. Domain tag `"WRELA-V2-DISK-BLK\0"` (18 bytes) and magic `"WLOG"` (4 bytes)
    let tag_disk_blk_def = admit_def_const_safe(
        core,
        C_TAG_DISK_BLK,
        0,
        register_posix_disk_sigs,
        |a| Ok(mk_byte_list_lit(a, b"WRELA-V2-DISK-BLK\0")),
    )?;
    let magic_wlog_def = admit_def_const_safe(
        core,
        C_MAGIC_WLOG,
        0,
        register_posix_disk_sigs,
        |a| Ok(mk_byte_list_lit(a, b"WLOG")),
    )?;
    let magic_wlog_len = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let u8_t = ty_bv8(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let lit = mk_byte_list_lit(cp.arena_mut(), b"WLOG");
        let mc = cp.arena_mut().mk_const0(C_MAGIC_WLOG);
        let def_s = cp.arena_mut().mk_eq_typed(bs, mc, lit);
        let md = cp.ref_thm(magic_wlog_def, def_s);
        let len_c = cp.arena_mut().mk_const(C_LIST_LEN, vec![u8_t]);
        let s1 = cp.app_eq(len_c, md)?;
        let elems: Vec<TermId> = b"WLOG"
            .iter()
            .map(|&byte| {
                let n = mk_nat_numeral(cp.arena_mut(), byte as u128);
                mk_bv8_of_nat(cp.arena_mut(), n)
            })
            .collect();
        let s2 = cp_prove_list_len_lit(cp, na, u8_t, &elems)?;
        cp.trans(s1, s2)
    })?;

    // 2. LE4 <-> Bytes and LE8 <-> Bytes
    let le4_to_bytes_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let u8_t = ty_bv8(a);
        let p2 = ty_pair(a, u8_t, u8_t);
        let p3 = ty_pair(a, u8_t, p2);
        let b4 = ty_byte4(a);
        let vt = a.mk_fvar(0, b4);
        let b0 = mk_fst(a, u8_t, p3, vt);
        let r1 = mk_snd(a, u8_t, p3, vt);
        let b1 = mk_fst(a, u8_t, p2, r1);
        let r2 = mk_snd(a, u8_t, p2, r1);
        let b2 = mk_fst(a, u8_t, u8_t, r2);
        let b3 = mk_snd(a, u8_t, u8_t, r2);
        let body = mk_cons(
            a,
            u8_t,
            b0,
            mk_cons(a, u8_t, b1, mk_cons(a, u8_t, b2, mk_cons(a, u8_t, b3, mk_nil(a, u8_t)))),
        );
        Ok(mk_lam(a, 0, b4, body))
    };
    let le4_to_bytes_def = admit_def_const_safe(
        core,
        C_LE4_TO_BYTES,
        0,
        register_posix_disk_sigs,
        le4_to_bytes_rhs,
    )?;
    let le4_to_bytes_unfold = admit_unfold_safe(
        core,
        C_LE4_TO_BYTES,
        0,
        le4_to_bytes_def,
        |a| vec![ty_byte4(a)],
        register_posix_disk_sigs,
        le4_to_bytes_rhs,
    )?;

    let bytes_to_le4_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let u8_t = ty_bv8(a);
        let bs = ty_bytes(a);
        let p2 = ty_pair(a, u8_t, u8_t);
        let p3 = ty_pair(a, u8_t, p2);
        let vbs = a.mk_fvar(0, bs);
        let z8 = mk_bv8_zero(a);
        let b0 = mk_list_head_or(a, u8_t, z8, vbs);
        let t1 = mk_list_tail(a, u8_t, vbs);
        let b1 = mk_list_head_or(a, u8_t, z8, t1);
        let t2 = mk_list_tail(a, u8_t, t1);
        let b2 = mk_list_head_or(a, u8_t, z8, t2);
        let t3 = mk_list_tail(a, u8_t, t2);
        let b3 = mk_list_head_or(a, u8_t, z8, t3);
        let pair2 = mk_pair(a, u8_t, u8_t, b2, b3);
        let pair3 = mk_pair(a, u8_t, p2, b1, pair2);
        let body = mk_pair(a, u8_t, p3, b0, pair3);
        Ok(mk_lam(a, 0, bs, body))
    };
    let bytes_to_le4_def = admit_def_const_safe(
        core,
        C_BYTES_TO_LE4,
        0,
        register_posix_disk_sigs,
        bytes_to_le4_rhs,
    )?;
    let bytes_to_le4_unfold = admit_unfold_safe(
        core,
        C_BYTES_TO_LE4,
        0,
        bytes_to_le4_def,
        |a| vec![ty_bytes(a)],
        register_posix_disk_sigs,
        bytes_to_le4_rhs,
    )?;

    let le4_bytes_len = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let u8_t = ty_bv8(cp.arena_mut());
        let p2 = ty_pair(cp.arena_mut(), u8_t, u8_t);
        let p3 = ty_pair(cp.arena_mut(), u8_t, p2);
        let b4 = ty_byte4(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let vt = cp.arena_mut().mk_fvar(0, b4);
        let b0 = mk_fst(cp.arena_mut(), u8_t, p3, vt);
        let r1 = mk_snd(cp.arena_mut(), u8_t, p3, vt);
        let b1 = mk_fst(cp.arena_mut(), u8_t, p2, r1);
        let r2 = mk_snd(cp.arena_mut(), u8_t, p2, r1);
        let b2 = mk_fst(cp.arena_mut(), u8_t, u8_t, r2);
        let b3 = mk_snd(cp.arena_mut(), u8_t, u8_t, r2);
        let rhs = mk_cons(
            cp.arena_mut(),
            u8_t,
            b0,
            mk_cons(cp.arena_mut(), u8_t, b1, mk_cons(cp.arena_mut(), u8_t, b2, mk_cons(cp.arena_mut(), u8_t, b3, mk_nil(cp.arena_mut(), u8_t)))),
        );
        let u = cp.ref_thm(le4_to_bytes_unfold, cp.arena_mut().mk_eq_typed(bs, mk_le4_to_bytes(cp.arena_mut(), vt), rhs));
        let len_c = cp.arena_mut().mk_const(C_LIST_LEN, vec![u8_t]);
        let s1 = cp.app_eq(len_c, u)?;
        let s2 = cp_prove_list_len_lit(cp, na, u8_t, &[b0, b1, b2, b3])?;
        cp.trans(s1, s2)
    })?;

    let le4_bytes_roundtrip = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let u8_t = ty_bv8(cp.arena_mut());
        let p2 = ty_pair(cp.arena_mut(), u8_t, u8_t);
        let p3 = ty_pair(cp.arena_mut(), u8_t, p2);
        let b4 = ty_byte4(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let vt = cp.arena_mut().mk_fvar(0, b4);
        let z8 = mk_bv8_zero(cp.arena_mut());
        let b0 = mk_fst(cp.arena_mut(), u8_t, p3, vt);
        let r1 = mk_snd(cp.arena_mut(), u8_t, p3, vt);
        let b1 = mk_fst(cp.arena_mut(), u8_t, p2, r1);
        let r2 = mk_snd(cp.arena_mut(), u8_t, p2, r1);
        let b2 = mk_fst(cp.arena_mut(), u8_t, u8_t, r2);
        let b3 = mk_snd(cp.arena_mut(), u8_t, u8_t, r2);
        let l3 = mk_cons(cp.arena_mut(), u8_t, b3, mk_nil(cp.arena_mut(), u8_t));
        let l2 = mk_cons(cp.arena_mut(), u8_t, b2, l3);
        let l1 = mk_cons(cp.arena_mut(), u8_t, b1, l2);
        let l0 = mk_cons(cp.arena_mut(), u8_t, b0, l1);

        let u_enc = cp.ref_thm(le4_to_bytes_unfold, cp.arena_mut().mk_eq_typed(bs, mk_le4_to_bytes(cp.arena_mut(), vt), l0));
        let b2l_c = cp.arena_mut().mk_const0(C_BYTES_TO_LE4);
        let s1 = cp.app_eq(b2l_c, u_enc)?;

        let u_dec_s = {
            let zbs = cp.arena_mut().mk_fvar(0, bs);
            let zb0 = mk_list_head_or(cp.arena_mut(), u8_t, z8, zbs);
            let zt1 = mk_list_tail(cp.arena_mut(), u8_t, zbs);
            let zb1 = mk_list_head_or(cp.arena_mut(), u8_t, z8, zt1);
            let zt2 = mk_list_tail(cp.arena_mut(), u8_t, zt1);
            let zb2 = mk_list_head_or(cp.arena_mut(), u8_t, z8, zt2);
            let zt3 = mk_list_tail(cp.arena_mut(), u8_t, zt2);
            let zb3 = mk_list_head_or(cp.arena_mut(), u8_t, z8, zt3);
            let rhs = mk_pair(
                cp.arena_mut(),
                u8_t,
                p3,
                zb0,
                mk_pair(cp.arena_mut(), u8_t, p2, zb1, mk_pair(cp.arena_mut(), u8_t, u8_t, zb2, zb3)),
            );
            cp.arena_mut().mk_eq_typed(b4, mk_bytes_to_le4(cp.arena_mut(), zbs), rhs)
        };
        let s2 = cp.use_lemma(bytes_to_le4_unfold, u_dec_s, vec![], vec![(0, bs, l0)])?;

        let hoc_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let lt = ty_list(cp.arena_mut(), tv0);
            let zd = cp.arena_mut().mk_fvar(0, tv0);
            let ze = cp.arena_mut().mk_fvar(2, tv0);
            let zt = cp.arena_mut().mk_fvar(3, lt);
            cp.arena_mut().mk_eq_typed(tv0, mk_list_head_or(cp.arena_mut(), tv0, zd, mk_cons(cp.arena_mut(), tv0, ze, zt)), ze)
        };
        let tc_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let lt = ty_list(cp.arena_mut(), tv0);
            let ze = cp.arena_mut().mk_fvar(1, tv0);
            let zt = cp.arena_mut().mk_fvar(2, lt);
            cp.arena_mut().mk_eq_typed(lt, mk_list_tail(cp.arena_mut(), tv0, mk_cons(cp.arena_mut(), tv0, ze, zt)), zt)
        };
        let ho_z8 = {
            let c = cp.arena_mut().mk_const(C_LIST_HEAD_OR, vec![u8_t]);
            cp.arena_mut().mk_app(c, z8)
        };
        let tl_c = cp.arena_mut().mk_const(C_LIST_TAIL, vec![u8_t]);

        let e0 = cp.use_lemma(lc.list_head_or_cons, hoc_s, vec![(0, u8_t)], vec![(0, u8_t, z8), (2, u8_t, b0), (3, bs, l1)])?;
        let t1_eq = cp.use_lemma(lc.list_tail_cons, tc_s, vec![(0, u8_t)], vec![(1, u8_t, b0), (2, bs, l1)])?;
        let e1 = cp.trans(
            cp.app_eq(ho_z8, t1_eq)?,
            cp.use_lemma(lc.list_head_or_cons, hoc_s, vec![(0, u8_t)], vec![(0, u8_t, z8), (2, u8_t, b1), (3, bs, l2)])?,
        )?;
        let t2_eq = cp.trans(
            cp.app_eq(tl_c, t1_eq)?,
            cp.use_lemma(lc.list_tail_cons, tc_s, vec![(0, u8_t)], vec![(1, u8_t, b1), (2, bs, l2)])?,
        )?;
        let e2 = cp.trans(
            cp.app_eq(ho_z8, t2_eq)?,
            cp.use_lemma(lc.list_head_or_cons, hoc_s, vec![(0, u8_t)], vec![(0, u8_t, z8), (2, u8_t, b2), (3, bs, l3)])?,
        )?;
        let t3_eq = cp.trans(
            cp.app_eq(tl_c, t2_eq)?,
            cp.use_lemma(lc.list_tail_cons, tc_s, vec![(0, u8_t)], vec![(1, u8_t, b2), (2, bs, l3)])?,
        )?;
        let nil8 = mk_nil(cp.arena_mut(), u8_t);
        let e3 = cp.trans(
            cp.app_eq(ho_z8, t3_eq)?,
            cp.use_lemma(lc.list_head_or_cons, hoc_s, vec![(0, u8_t)], vec![(0, u8_t, z8), (2, u8_t, b3), (3, bs, nil8)])?,
        )?;

        let p_c2 = cp.arena_mut().mk_const(C_PAIR, vec![u8_t, u8_t]);
        let p_c3 = cp.arena_mut().mk_const(C_PAIR, vec![u8_t, p2]);
        let p_c4 = cp.arena_mut().mk_const(C_PAIR, vec![u8_t, p3]);
        let eq_r2 = cp.trans(cp.app2_eq(p_c2, e2, e3)?, cp.pair_surj(l, u8_t, u8_t, r2)?)?;
        let eq_r1 = cp.trans(cp.app2_eq(p_c3, e1, eq_r2)?, cp.pair_surj(l, u8_t, p2, r1)?)?;
        let eq_t = cp.trans(cp.app2_eq(p_c4, e0, eq_r1)?, cp.pair_surj(l, u8_t, p3, vt)?)?;
        cp.trans_chain(&[s1, s2, eq_t])
    })?;

    // LE8_TO_BYTES (lo4, hi4) := APPEND (LE4_TO_BYTES lo4) (LE4_TO_BYTES hi4)
    let le8_to_bytes_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let u8_t = ty_bv8(a);
        let b4 = ty_byte4(a);
        let b8 = ty_byte8(a);
        let vt = a.mk_fvar(0, b8);
        let lo = mk_le4_to_bytes(a, mk_fst(a, b4, b4, vt));
        let hi = mk_le4_to_bytes(a, mk_snd(a, b4, b4, vt));
        Ok(mk_lam(a, 0, b8, mk_append(a, u8_t, lo, hi)))
    };
    let le8_to_bytes_def = admit_def_const_safe(
        core,
        C_LE8_TO_BYTES,
        0,
        register_posix_disk_sigs,
        le8_to_bytes_rhs,
    )?;
    let le8_to_bytes_unfold = admit_unfold_safe(
        core,
        C_LE8_TO_BYTES,
        0,
        le8_to_bytes_def,
        |a| vec![ty_byte8(a)],
        register_posix_disk_sigs,
        le8_to_bytes_rhs,
    )?;

    let bytes_to_le8_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let u8_t = ty_bv8(a);
        let b4 = ty_byte4(a);
        let bs = ty_bytes(a);
        let vbs = a.mk_fvar(0, bs);
        let n4 = mk_nat_numeral(a, 4);
        let lo = mk_bytes_to_le4(a, mk_list_take(a, u8_t, n4, vbs));
        let hi = mk_bytes_to_le4(a, mk_list_drop(a, u8_t, n4, vbs));
        Ok(mk_lam(a, 0, bs, mk_pair(a, b4, b4, lo, hi)))
    };
    let bytes_to_le8_def = admit_def_const_safe(
        core,
        C_BYTES_TO_LE8,
        0,
        register_posix_disk_sigs,
        bytes_to_le8_rhs,
    )?;
    let bytes_to_le8_unfold = admit_unfold_safe(
        core,
        C_BYTES_TO_LE8,
        0,
        bytes_to_le8_def,
        |a| vec![ty_bytes(a)],
        register_posix_disk_sigs,
        bytes_to_le8_rhs,
    )?;

    let le8_bytes_len = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let u8_t = ty_bv8(cp.arena_mut());
        let b4 = ty_byte4(cp.arena_mut());
        let b8 = ty_byte8(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let vt = cp.arena_mut().mk_fvar(0, b8);
        let lo4 = mk_fst(cp.arena_mut(), b4, b4, vt);
        let hi4 = mk_snd(cp.arena_mut(), b4, b4, vt);
        let lo_bs = mk_le4_to_bytes(cp.arena_mut(), lo4);
        let hi_bs = mk_le4_to_bytes(cp.arena_mut(), hi4);
        let u = cp.ref_thm(
            le8_to_bytes_unfold,
            cp.arena_mut().mk_eq_typed(bs, mk_le8_to_bytes(cp.arena_mut(), vt), mk_append(cp.arena_mut(), u8_t, lo_bs, hi_bs)),
        );
        let len_c = cp.arena_mut().mk_const(C_LIST_LEN, vec![u8_t]);
        let s1 = cp.app_eq(len_c, u)?;
        let la_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let l0 = ty_list(cp.arena_mut(), tv0);
            let zx = cp.arena_mut().mk_fvar(0, l0);
            let zy = cp.arena_mut().mk_fvar(1, l0);
            cp.arena_mut().mk_eq_typed(
                nat,
                mk_list_len(cp.arena_mut(), tv0, mk_append(cp.arena_mut(), tv0, zx, zy)),
                mk_nat_add(cp.arena_mut(), mk_list_len(cp.arena_mut(), tv0, zx), mk_list_len(cp.arena_mut(), tv0, zy)),
            )
        };
        let s2 = cp.use_lemma(lc.list_len_append, la_s, vec![(0, u8_t)], vec![(0, bs, lo_bs), (1, bs, hi_bs)])?;
        let n4 = mk_nat_numeral(cp.arena_mut(), 4);
        let l4_s = {
            let zt = cp.arena_mut().mk_fvar(0, b4);
            cp.arena_mut().mk_eq_typed(nat, mk_list_len(cp.arena_mut(), u8_t, mk_le4_to_bytes(cp.arena_mut(), zt)), n4)
        };
        let l_lo = cp.use_lemma(le4_bytes_len, l4_s, vec![], vec![(0, b4, lo4)])?;
        let l_hi = cp.use_lemma(le4_bytes_len, l4_s, vec![], vec![(0, b4, hi4)])?;
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let s3 = cp.app2_eq(add_c, l_lo, l_hi)?; // 4 + 4
        // 4 + 4 = 8 via prove_numeral_eq_unary
        let u4 = cp.prove_numeral_eq_unary(na, 4)?;
        let u8 = cp.prove_numeral_eq_unary(na, 8)?;
        let s4 = cp.app2_eq(add_c, u4, u4)?;
        let mut cur = s4;
        let unary4 = cp.mk_nat_unary(4);
        for k in (0..4).rev() {
            let uk = cp.mk_nat_unary(k);
            let asl = cp.nat_add_suc_l(na, uk, unary4);
            // wrap with (3 - k) Sucs
            let mut step = asl;
            let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
            for _ in 0..(3 - k) {
                step = cp.app_eq(suc_c, step)?;
            }
            cur = cp.trans(cur, step)?;
        }
        let az = {
            let mut step = cp.nat_add_zero_l(na, unary4);
            let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
            for _ in 0..4 {
                step = cp.app_eq(suc_c, step)?;
            }
            step
        };
        let u8_s = cp.sym(u8)?;
        cp.trans_chain(&[s1, s2, s3, cur, az, u8_s])
    })?;

    let le8_bytes_roundtrip = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let u8_t = ty_bv8(cp.arena_mut());
        let b4 = ty_byte4(cp.arena_mut());
        let b8 = ty_byte8(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let vt = cp.arena_mut().mk_fvar(0, b8);
        let n4 = mk_nat_numeral(cp.arena_mut(), 4);
        let lo4 = mk_fst(cp.arena_mut(), b4, b4, vt);
        let hi4 = mk_snd(cp.arena_mut(), b4, b4, vt);
        let lo_bs = mk_le4_to_bytes(cp.arena_mut(), lo4);
        let hi_bs = mk_le4_to_bytes(cp.arena_mut(), hi4);
        let app = mk_append(cp.arena_mut(), u8_t, lo_bs, hi_bs);

        let u_enc = cp.ref_thm(le8_to_bytes_unfold, cp.arena_mut().mk_eq_typed(bs, mk_le8_to_bytes(cp.arena_mut(), vt), app));
        let b2l8_c = cp.arena_mut().mk_const0(C_BYTES_TO_LE8);
        let s1 = cp.app_eq(b2l8_c, u_enc)?;
        let u_dec_s = {
            let zbs = cp.arena_mut().mk_fvar(0, bs);
            let rhs = mk_pair(
                cp.arena_mut(),
                b4,
                b4,
                mk_bytes_to_le4(cp.arena_mut(), mk_list_take(cp.arena_mut(), u8_t, n4, zbs)),
                mk_bytes_to_le4(cp.arena_mut(), mk_list_drop(cp.arena_mut(), u8_t, n4, zbs)),
            );
            cp.arena_mut().mk_eq_typed(b8, mk_bytes_to_le8(cp.arena_mut(), zbs), rhs)
        };
        let s2 = cp.use_lemma(bytes_to_le8_unfold, u_dec_s, vec![], vec![(0, bs, app)])?;

        let l4_s = {
            let zt = cp.arena_mut().mk_fvar(0, b4);
            cp.arena_mut().mk_eq_typed(nat, mk_list_len(cp.arena_mut(), u8_t, mk_le4_to_bytes(cp.arena_mut(), zt)), n4)
        };
        let l_lo = cp.use_lemma(le4_bytes_len, l4_s, vec![], vec![(0, b4, lo4)])?;
        let l_lo_s = cp.sym(l_lo)?; // 4 = len lo_bs
        let take_c = cp.arena_mut().mk_const(C_LIST_TAKE, vec![u8_t]);
        let drop_c = cp.arena_mut().mk_const(C_LIST_DROP, vec![u8_t]);
        let r_app = cp.refl(app)?;
        let tk_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let l0 = ty_list(cp.arena_mut(), tv0);
            let zx = cp.arena_mut().mk_fvar(0, l0);
            let zy = cp.arena_mut().mk_fvar(1, l0);
            cp.arena_mut().mk_eq_typed(l0, mk_list_take(cp.arena_mut(), tv0, mk_list_len(cp.arena_mut(), tv0, zx), mk_append(cp.arena_mut(), tv0, zx, zy)), zx)
        };
        let dr_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let l0 = ty_list(cp.arena_mut(), tv0);
            let zx = cp.arena_mut().mk_fvar(0, l0);
            let zy = cp.arena_mut().mk_fvar(1, l0);
            cp.arena_mut().mk_eq_typed(l0, mk_list_drop(cp.arena_mut(), tv0, mk_list_len(cp.arena_mut(), tv0, zx), mk_append(cp.arena_mut(), tv0, zx, zy)), zy)
        };
        let tk_eq = cp.trans(
            cp.app2_eq(take_c, l_lo_s, r_app)?,
            cp.use_lemma(lc.list_take_append_len, tk_s, vec![(0, u8_t)], vec![(0, bs, lo_bs), (1, bs, hi_bs)])?,
        )?;
        let dr_eq = cp.trans(
            cp.app2_eq(drop_c, l_lo_s, r_app)?,
            cp.use_lemma(lc.list_drop_append_len, dr_s, vec![(0, u8_t)], vec![(0, bs, lo_bs), (1, bs, hi_bs)])?,
        )?;
        let rt4_s = {
            let zt = cp.arena_mut().mk_fvar(0, b4);
            cp.arena_mut().mk_eq_typed(b4, mk_bytes_to_le4(cp.arena_mut(), mk_le4_to_bytes(cp.arena_mut(), zt)), zt)
        };
        let b2l4_c = cp.arena_mut().mk_const0(C_BYTES_TO_LE4);
        let lo_rt = cp.trans(
            cp.app_eq(b2l4_c, tk_eq)?,
            cp.use_lemma(le4_bytes_roundtrip, rt4_s, vec![], vec![(0, b4, lo4)])?,
        )?;
        let hi_rt = cp.trans(
            cp.app_eq(b2l4_c, dr_eq)?,
            cp.use_lemma(le4_bytes_roundtrip, rt4_s, vec![], vec![(0, b4, hi4)])?,
        )?;
        let pair_c = cp.arena_mut().mk_const(C_PAIR, vec![b4, b4]);
        let s3 = cp.app2_eq(pair_c, lo_rt, hi_rt)?;
        let s4 = cp.pair_surj(l, b4, b4, vt)?;
        cp.trans_chain(&[s1, s2, s3, s4])
    })?;

    // 3. Record framing: body, preimage, frame, encode_disk_blk
    let body_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let u8_t = ty_bv8(a);
        let u64_t = ty_bv64(a);
        let d128 = ty_digest128(a);
        let bs = ty_bytes(a);
        let ve = a.mk_fvar(0, u64_t);
        let vs = a.mk_fvar(1, u64_t);
        let vp = a.mk_fvar(2, d128);
        let vpl = a.mk_fvar(3, bs);
        let ep_bs = mk_le8_to_bytes(a, mk_u64_to_le8(a, ve));
        let sq_bs = mk_le8_to_bytes(a, mk_u64_to_le8(a, vs));
        let pv_bs = mk_rep_digest128(a, vp);
        let plen_bs = mk_le4_to_bytes(a, mk_u32_to_le4(a, mk_bv32_of_nat(a, mk_list_len(a, u8_t, vpl))));
        let body = mk_append(
            a,
            u8_t,
            ep_bs,
            mk_append(
                a,
                u8_t,
                sq_bs,
                mk_append(a, u8_t, pv_bs, mk_append(a, u8_t, plen_bs, vpl)),
            ),
        );
        Ok(mk_lam_many(a, &[(0, u64_t), (1, u64_t), (2, d128), (3, bs)], body))
    };
    let disk_blk_body_def =
        admit_def_const_safe(core, C_DISK_BLK_BODY, 0, register_posix_disk_sigs, body_rhs)?;
    let disk_blk_body_unfold = admit_unfold_safe(
        core,
        C_DISK_BLK_BODY,
        0,
        disk_blk_body_def,
        |a| vec![ty_bv64(a), ty_bv64(a), ty_digest128(a), ty_bytes(a)],
        register_posix_disk_sigs,
        body_rhs,
    )?;

    let preimage_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let u8_t = ty_bv8(a);
        let u64_t = ty_bv64(a);
        let d128 = ty_digest128(a);
        let bs = ty_bytes(a);
        let ve = a.mk_fvar(0, u64_t);
        let vs = a.mk_fvar(1, u64_t);
        let vp = a.mk_fvar(2, d128);
        let vpl = a.mk_fvar(3, bs);
        let tag = a.mk_const0(C_TAG_DISK_BLK);
        let bd = mk_disk_blk_body(a, ve, vs, vp, vpl);
        Ok(mk_lam_many(
            a,
            &[(0, u64_t), (1, u64_t), (2, d128), (3, bs)],
            mk_append(a, u8_t, tag, bd),
        ))
    };
    let disk_blk_preimage_def = admit_def_const_safe(
        core,
        C_DISK_BLK_PREIMAGE,
        0,
        register_posix_disk_sigs,
        preimage_rhs,
    )?;
    let disk_blk_preimage_unfold = admit_unfold_safe(
        core,
        C_DISK_BLK_PREIMAGE,
        0,
        disk_blk_preimage_def,
        |a| vec![ty_bv64(a), ty_bv64(a), ty_digest128(a), ty_bytes(a)],
        register_posix_disk_sigs,
        preimage_rhs,
    )?;

    let frame_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let u8_t = ty_bv8(a);
        let u64_t = ty_bv64(a);
        let d128 = ty_digest128(a);
        let bs = ty_bytes(a);
        let ve = a.mk_fvar(0, u64_t);
        let vs = a.mk_fvar(1, u64_t);
        let vp = a.mk_fvar(2, d128);
        let vpl = a.mk_fvar(3, bs);
        let vd = a.mk_fvar(4, d128);
        let magic = a.mk_const0(C_MAGIC_WLOG);
        let bd = mk_disk_blk_body(a, ve, vs, vp, vpl);
        let db = mk_rep_digest128(a, vd);
        let body = mk_append(a, u8_t, magic, mk_append(a, u8_t, bd, db));
        Ok(mk_lam_many(
            a,
            &[(0, u64_t), (1, u64_t), (2, d128), (3, bs), (4, d128)],
            body,
        ))
    };
    let disk_blk_frame_def = admit_def_const_safe(
        core,
        C_DISK_BLK_FRAME,
        0,
        register_posix_disk_sigs,
        frame_rhs,
    )?;
    let disk_blk_frame_unfold = admit_unfold_safe(
        core,
        C_DISK_BLK_FRAME,
        0,
        disk_blk_frame_def,
        |a| vec![ty_bv64(a), ty_bv64(a), ty_digest128(a), ty_bytes(a), ty_digest128(a)],
        register_posix_disk_sigs,
        frame_rhs,
    )?;

    let encode_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let h_ty = ty_hash_fn(a);
        let u64_t = ty_bv64(a);
        let d128 = ty_digest128(a);
        let bs = ty_bytes(a);
        let vh = a.mk_fvar(0, h_ty);
        let ve = a.mk_fvar(1, u64_t);
        let vs = a.mk_fvar(2, u64_t);
        let vp = a.mk_fvar(3, d128);
        let vpl = a.mk_fvar(4, bs);
        let dig = a.mk_app(vh, mk_disk_blk_preimage(a, ve, vs, vp, vpl));
        let body = mk_disk_blk_frame(a, ve, vs, vp, vpl, dig);
        Ok(mk_lam_many(
            a,
            &[(0, h_ty), (1, u64_t), (2, u64_t), (3, d128), (4, bs)],
            body,
        ))
    };
    let encode_disk_blk_def = admit_def_const_safe(
        core,
        C_ENCODE_DISK_BLK,
        0,
        register_posix_disk_sigs,
        encode_rhs,
    )?;
    let encode_disk_blk_unfold = admit_unfold_safe(
        core,
        C_ENCODE_DISK_BLK,
        0,
        encode_disk_blk_def,
        |a| vec![ty_hash_fn(a), ty_bv64(a), ty_bv64(a), ty_digest128(a), ty_bytes(a)],
        register_posix_disk_sigs,
        encode_rhs,
    )?;

    // 4. PARSE_DISK_BLK raw (sequential take/drop, zero offset arithmetic!)
    let parse_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let u8_t = ty_bv8(a);
        let u64_t = ty_bv64(a);
        let d128 = ty_digest128(a);
        let bs = ty_bytes(a);
        let parsed_t = ty_parsed_blk(a);
        let opt_p = ty_option(a, parsed_t);
        let vraw = a.mk_fvar(0, bs);
        let n4 = mk_nat_numeral(a, 4);
        let n8 = mk_nat_numeral(a, 8);
        let n128 = mk_nat_numeral(a, 128);

        let magic_bs = mk_list_take(a, u8_t, n4, vraw);
        let r1 = mk_list_drop(a, u8_t, n4, vraw);
        let ep_bs = mk_list_take(a, u8_t, n8, r1);
        let r2 = mk_list_drop(a, u8_t, n8, r1);
        let sq_bs = mk_list_take(a, u8_t, n8, r2);
        let r3 = mk_list_drop(a, u8_t, n8, r2);
        let pv_bs = mk_list_take(a, u8_t, n128, r3);
        let r4 = mk_list_drop(a, u8_t, n128, r3);
        let pl_len_bs = mk_list_take(a, u8_t, n4, r4);
        let r5 = mk_list_drop(a, u8_t, n4, r4);
        let plen = mk_bv32_rep(a, mk_le4_to_u32(a, mk_bytes_to_le4(a, pl_len_bs)));
        let pl_bs = mk_list_take(a, u8_t, plen, r5);
        let r6 = mk_list_drop(a, u8_t, plen, r5);
        let dig_bs = mk_list_take(a, u8_t, n128, r6);

        let g1 = a.mk_eq_typed(bs, magic_bs, a.mk_const0(C_MAGIC_WLOG));
        let g2 = a.mk_eq_typed(nat, mk_list_len(a, u8_t, ep_bs), n8);
        let g3 = a.mk_eq_typed(nat, mk_list_len(a, u8_t, sq_bs), n8);
        let g4 = a.mk_eq_typed(nat, mk_list_len(a, u8_t, pv_bs), n128);
        let g5 = a.mk_eq_typed(nat, mk_list_len(a, u8_t, pl_len_bs), n4);
        let g6 = a.mk_eq_typed(nat, mk_list_len(a, u8_t, pl_bs), plen);
        let g7 = a.mk_eq_typed(nat, mk_list_len(a, u8_t, dig_bs), n128);
        let ok = mk_c_and(
            a,
            g1,
            mk_c_and(
                a,
                g2,
                mk_c_and(a, g3, mk_c_and(a, g4, mk_c_and(a, g5, mk_c_and(a, g6, g7)))),
            ),
        );

        let ep = mk_le8_to_u64(a, mk_bytes_to_le8(a, ep_bs));
        let sq = mk_le8_to_u64(a, mk_bytes_to_le8(a, sq_bs));
        let pv = mk_abs_digest128(a, pv_bs);
        let dg = mk_abs_digest128(a, dig_bs);
        let p3 = mk_pair(a, bs, d128, pl_bs, dg);
        let p2 = mk_pair(a, d128, ty_pair(a, bs, d128), pv, p3);
        let p1 = mk_pair(a, u64_t, ty_pair(a, d128, ty_pair(a, bs, d128)), sq, p2);
        let tup = mk_pair(a, u64_t, ty_pair(a, u64_t, ty_pair(a, d128, ty_pair(a, bs, d128))), ep, p1);
        let body = mk_c_cond(a, opt_p, ok, mk_some(a, parsed_t, tup), mk_none(a, parsed_t));
        Ok(mk_lam(a, 0, bs, body))
    };
    let parse_disk_blk_def = admit_def_const_safe(
        core,
        C_PARSE_DISK_BLK,
        0,
        register_posix_disk_sigs,
        parse_rhs,
    )?;
    let parse_disk_blk_unfold = admit_unfold_safe(
        core,
        C_PARSE_DISK_BLK,
        0,
        parse_disk_blk_def,
        |a| vec![ty_bytes(a)],
        register_posix_disk_sigs,
        parse_rhs,
    )?;

    // Helper: parse_disk_blk_nil: PARSE_DISK_BLK [] = NONE
    let parse_disk_blk_nil = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let u8_t = ty_bv8(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let parsed_t = ty_parsed_blk(cp.arena_mut());
        let opt_p = ty_option(cp.arena_mut(), parsed_t);
        let nil8 = mk_nil(cp.arena_mut(), u8_t);
        let n4 = mk_nat_numeral(cp.arena_mut(), 4);
        let raw_rhs = parse_rhs(cp.arena_mut())?;
        let raw_v0 = cp.arena_mut().mk_fvar(0, bs);
        let b_unf = cp.beta(raw_rhs, raw_v0)?;
        let (_, _, unf_rhs) = cp.arena().dest_eq(b_unf.concl)?;
        let u_s = cp.arena_mut().mk_eq_typed(opt_p, mk_parse_disk_blk(cp.arena_mut(), raw_v0), unf_rhs);
        let u = cp.use_lemma(parse_disk_blk_unfold, u_s, vec![], vec![(0, bs, nil8)])?;
        let (_, _, u_rhs) = cp.arena().dest_eq(u.concl)?;
        let (c_app, else_tm) = crate::logic::dest_app(cp.arena(), u_rhs)?;
        let (c_app2, then_tm) = crate::logic::dest_app(cp.arena(), c_app)?;
        let (_, ok_tm) = crate::logic::dest_app(cp.arena(), c_app2)?;

        // Prove ¬ok_tm by showing ¬(LIST_TAKE 4 [] = MAGIC_WLOG)
        // LIST_TAKE 4 [] = [] (4 = Suc 3, or take_append_len with xs = [], or take_unfold):
        // Even simpler: LIST_TAKE 4 [] = [] -> LIST_LEN (LIST_TAKE 4 []) = 0 != 4 = LIST_LEN MAGIC_WLOG!
        let not_ok = {
            let h_ok = cp.assume(ok_tm);
            let h_g1 = cp.conj_l(l, h_ok)?; // take 4 [] = MAGIC_WLOG
            // Prove take 4 [] = [] via nat_rec_suc on 4 = Suc 3 + head_opt_nil + opt_case_none!
            let tk4_nil = {
                let nat = ty_nat(cp.arena_mut());
                let ll = cp.arena_mut().ty_fun(bs, bs);
                let vk = cp.arena_mut().mk_fvar(2, nat);
                let vrec = cp.arena_mut().mk_fvar(3, ll);
                let vys = cp.arena_mut().mk_fvar(4, bs);
                let vh = cp.arena_mut().mk_fvar(5, u8_t);
                let base_fn = mk_lam(cp.arena_mut(), 4, bs, nil8);
                let hopt = mk_list_head_opt(cp.arena_mut(), u8_t, vys);
                let tail_y = mk_list_tail(cp.arena_mut(), u8_t, vys);
                let on_some = mk_lam(cp.arena_mut(), 5, u8_t, mk_cons(cp.arena_mut(), u8_t, vh, cp.arena_mut().mk_app(vrec, tail_y)));
                let oc = mk_opt_case(cp.arena_mut(), u8_t, bs, hopt, nil8, on_some);
                let step_fn = mk_lam_many(cp.arena_mut(), &[(2, nat), (3, ll), (4, bs)], oc);
                let unf_tk_s = {
                    let tv0 = cp.arena_mut().ty_var(0);
                    let l0 = ty_list(cp.arena_mut(), tv0);
                    let ll0 = cp.arena_mut().ty_fun(l0, l0);
                    let zn = cp.arena_mut().mk_fvar(0, nat);
                    let zxs = cp.arena_mut().mk_fvar(1, l0);
                    let zk = cp.arena_mut().mk_fvar(2, nat);
                    let zrec = cp.arena_mut().mk_fvar(3, ll0);
                    let zys = cp.arena_mut().mk_fvar(4, l0);
                    let zh = cp.arena_mut().mk_fvar(5, tv0);
                    let nil0 = mk_nil(cp.arena_mut(), tv0);
                    let bf = mk_lam(cp.arena_mut(), 4, l0, nil0);
                    let ho = mk_list_head_opt(cp.arena_mut(), tv0, zys);
                    let ty_l = mk_list_tail(cp.arena_mut(), tv0, zys);
                    let os = mk_lam(cp.arena_mut(), 5, tv0, mk_cons(cp.arena_mut(), tv0, zh, cp.arena_mut().mk_app(zrec, ty_l)));
                    let ocv = mk_opt_case(cp.arena_mut(), tv0, l0, ho, nil0, os);
                    let sf = mk_lam_many(cp.arena_mut(), &[(2, nat), (3, ll0), (4, l0)], ocv);
                    cp.arena_mut().mk_eq_typed(
                        l0,
                        mk_list_take(cp.arena_mut(), tv0, zn, zxs),
                        cp.arena_mut().mk_app(mk_nat_rec(cp.arena_mut(), ll0, bf, sf, zn), zxs),
                    )
                };
                let n3_un = cp.mk_nat_unary(3);
                let n4_eq_s3 = cp.prove_numeral_eq_unary(na, 4)?; // 4 = Suc (Suc (Suc (Suc 0)))
                let take_c = cp.arena_mut().mk_const(C_LIST_TAKE, vec![u8_t]);
                let r_nil = cp.refl(nil8)?;
                let p0 = cp.app2_eq(take_c, n4_eq_s3, r_nil)?;
                let s3 = mk_nat_suc(cp.arena_mut(), n3_un);
                let p1 = cp.use_lemma(lc.list_take_unfold, unf_tk_s, vec![(0, u8_t)], vec![(0, nat, s3), (1, bs, nil8)])?;
                let p2 = cp.mk_comb(cp.nat_rec_suc(na, ll, base_fn, step_fn, n3_un)?, r_nil)?;
                let rec_3 = mk_nat_rec(cp.arena_mut(), ll, base_fn, step_fn, n3_un);
                let p3 = cp.beta_reduce_n(step_fn, &[n3_un, rec_3, nil8])?;
                let hon_s = {
                    let tv0 = cp.arena_mut().ty_var(0);
                    let o0 = ty_option(cp.arena_mut(), tv0);
                    cp.arena_mut().mk_eq_typed(o0, mk_list_head_opt(cp.arena_mut(), tv0, mk_nil(cp.arena_mut(), tv0)), mk_none(cp.arena_mut(), tv0))
                };
                let hon = cp.use_lemma(lc.list_head_opt_nil, hon_s, vec![(0, u8_t)], vec![])?;
                let (_, _, p3_rhs) = cp.arena().dest_eq(p3.concl)?;
                let (_, os_tm) = crate::logic::dest_app(cp.arena(), p3_rhs)?;
                let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![u8_t, bs]);
                let r_os = cp.refl(os_tm)?;
                let p4 = cp.app_many_eq(oc_c, &[hon, r_nil, r_os])?;
                let p5 = cp_opt_case_none(cp, na, u8_t, bs, nil8, os_tm)?;
                cp.trans_chain(&[p0, p1, p2, p3, p4, p5])?
            };
            let nil_eq_magic = cp.trans(cp.sym(tk4_nil)?, h_g1)?;
            let magic_lit = mk_byte_list_lit(cp.arena_mut(), b"WLOG");
            let mc = cp.arena_mut().mk_const0(C_MAGIC_WLOG);
            let md = cp.ref_thm(magic_wlog_def, cp.arena_mut().mk_eq_typed(bs, mc, magic_lit));
            let nil_eq_cons = cp.trans(nil_eq_magic, md)?;
            let cons_eq_nil = cp.sym(nil_eq_cons)?;
            let (hd_app, tl_tm) = crate::logic::dest_app(cp.arena(), magic_lit)?;
            let (_, hd_tm) = crate::logic::dest_app(cp.arena(), hd_app)?;
            let neq = cp_list_cons_neq_nil(cp, nl, u8_t, hd_tm, tl_tm)?;
            let fls = cp.not_elim(l, neq, cons_eq_nil)?;
            cp.not_intro(l, ok_tm, fls)?
        };
        let _ = n4;
        let cf = cp_cond_of_false(cp, l, opt_p, not_ok, then_tm, else_tm)?;
        cp.trans(u, cf)
    })?;

    // 5. parse_disk_blk_frame:
    // LIST_LEN pl < BV32_MOD ==> PARSE_DISK_BLK (APPEND (DISK_BLK_FRAME e s p pl d) pad) = SOME (e, s, p, pl, d)
    let parse_disk_blk_frame = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let u8_t = ty_bv8(cp.arena_mut());
        let u32_t = ty_bv32(cp.arena_mut());
        let u64_t = ty_bv64(cp.arena_mut());
        let b4 = ty_byte4(cp.arena_mut());
        let b8 = ty_byte8(cp.arena_mut());
        let d128 = ty_digest128(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let parsed_t = ty_parsed_blk(cp.arena_mut());
        let opt_p = ty_option(cp.arena_mut(), parsed_t);

        let ve = cp.arena_mut().mk_fvar(0, u64_t);
        let vs = cp.arena_mut().mk_fvar(1, u64_t);
        let vp = cp.arena_mut().mk_fvar(2, d128);
        let vpl = cp.arena_mut().mk_fvar(3, bs);
        let vd = cp.arena_mut().mk_fvar(4, d128);
        let vpad = cp.arena_mut().mk_fvar(5, bs);

        let n4 = mk_nat_numeral(cp.arena_mut(), 4);
        let n8 = mk_nat_numeral(cp.arena_mut(), 8);
        let n128 = mk_nat_numeral(cp.arena_mut(), 128);
        let len_pl = mk_list_len(cp.arena_mut(), u8_t, vpl);
        let hyp = mk_nat_lt(cp.arena_mut(), len_pl, cp.arena_mut().mk_const0(C_BV32_MOD));
        let h_lt = cp.assume(hyp);

        let magic = cp.arena_mut().mk_const0(C_MAGIC_WLOG);
        let ep_bs = mk_le8_to_bytes(cp.arena_mut(), mk_u64_to_le8(cp.arena_mut(), ve));
        let sq_bs = mk_le8_to_bytes(cp.arena_mut(), mk_u64_to_le8(cp.arena_mut(), vs));
        let pv_bs = mk_rep_digest128(cp.arena_mut(), vp);
        let plen_bs = mk_le4_to_bytes(cp.arena_mut(), mk_u32_to_le4(cp.arena_mut(), mk_bv32_of_nat(cp.arena_mut(), len_pl)));
        let dig_bs = mk_rep_digest128(cp.arena_mut(), vd);

        // Right-associated stream:
        // raw_flat = magic ++ (ep_bs ++ (sq_bs ++ (pv_bs ++ (plen_bs ++ (vpl ++ (dig_bs ++ vpad))))))
        let s6 = mk_append(cp.arena_mut(), u8_t, dig_bs, vpad);
        let s5 = mk_append(cp.arena_mut(), u8_t, vpl, s6);
        let s4 = mk_append(cp.arena_mut(), u8_t, plen_bs, s5);
        let s3 = mk_append(cp.arena_mut(), u8_t, pv_bs, s4);
        let s2 = mk_append(cp.arena_mut(), u8_t, sq_bs, s3);
        let s1 = mk_append(cp.arena_mut(), u8_t, ep_bs, s2);
        let s0 = mk_append(cp.arena_mut(), u8_t, magic, s1);

        // Show APPEND (DISK_BLK_FRAME e s p pl d) pad = s0
        let raw_orig = mk_append(cp.arena_mut(), u8_t, mk_disk_blk_frame(cp.arena_mut(), ve, vs, vp, vpl, vd), vpad);
        let assoc_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let l0 = ty_list(cp.arena_mut(), tv0);
            let zx = cp.arena_mut().mk_fvar(0, l0);
            let zy = cp.arena_mut().mk_fvar(1, l0);
            let zz = cp.arena_mut().mk_fvar(2, l0);
            cp.arena_mut().mk_eq_typed(
                l0,
                mk_append(cp.arena_mut(), tv0, mk_append(cp.arena_mut(), tv0, zx, zy), zz),
                mk_append(cp.arena_mut(), tv0, zx, mk_append(cp.arena_mut(), tv0, zy, zz)),
            )
        };
        let app_c = cp.arena_mut().mk_const(C_APPEND, vec![u8_t]);
        let raw_eq_s0 = {
            let bd = mk_disk_blk_body(cp.arena_mut(), ve, vs, vp, vpl);
            let uf_s = cp.arena_mut().mk_eq_typed(
                bs,
                mk_disk_blk_frame(cp.arena_mut(), ve, vs, vp, vpl, vd),
                mk_append(cp.arena_mut(), u8_t, magic, mk_append(cp.arena_mut(), u8_t, bd, dig_bs)),
            );
            let uf = cp.ref_thm(disk_blk_frame_unfold, uf_s);
            let r_pad = cp.refl(vpad)?;
            let e1 = cp.app2_eq(app_c, uf, r_pad)?;
            let bd_dig = mk_append(cp.arena_mut(), u8_t, bd, dig_bs);
            let e2 = cp.use_lemma(lc.list_append_assoc, assoc_s, vec![(0, u8_t)], vec![(0, bs, magic), (1, bs, bd_dig), (2, bs, vpad)])?;
            let e3_in = cp.use_lemma(lc.list_append_assoc, assoc_s, vec![(0, u8_t)], vec![(0, bs, bd), (1, bs, dig_bs), (2, bs, vpad)])?;
            let ub_s = cp.arena_mut().mk_eq_typed(
                bs,
                bd,
                mk_append(cp.arena_mut(), u8_t, ep_bs, mk_append(cp.arena_mut(), u8_t, sq_bs, mk_append(cp.arena_mut(), u8_t, pv_bs, mk_append(cp.arena_mut(), u8_t, plen_bs, vpl)))),
            );
            let ub = cp.ref_thm(disk_blk_body_unfold, ub_s);
            let r_s6 = cp.refl(s6)?;
            let e4_in = cp.app2_eq(app_c, ub, r_s6)?;
            // Re-associate 4 nested appends on the left
            let t_pl = mk_append(cp.arena_mut(), u8_t, plen_bs, vpl);
            let t_pv = mk_append(cp.arena_mut(), u8_t, pv_bs, t_pl);
            let t_sq = mk_append(cp.arena_mut(), u8_t, sq_bs, t_pv);
            let a1 = cp.use_lemma(lc.list_append_assoc, assoc_s, vec![(0, u8_t)], vec![(0, bs, ep_bs), (1, bs, t_sq), (2, bs, s6)])?;
            let a2 = cp.app2_eq(app_c, cp.refl(ep_bs)?, cp.use_lemma(lc.list_append_assoc, assoc_s, vec![(0, u8_t)], vec![(0, bs, sq_bs), (1, bs, t_pv), (2, bs, s6)])?)?;
            let a3 = cp.app2_eq(app_c, cp.refl(ep_bs)?, cp.app2_eq(app_c, cp.refl(sq_bs)?, cp.use_lemma(lc.list_append_assoc, assoc_s, vec![(0, u8_t)], vec![(0, bs, pv_bs), (1, bs, t_pl), (2, bs, s6)])?)?)?;
            let a4 = cp.app2_eq(app_c, cp.refl(ep_bs)?, cp.app2_eq(app_c, cp.refl(sq_bs)?, cp.app2_eq(app_c, cp.refl(pv_bs)?, cp.use_lemma(lc.list_append_assoc, assoc_s, vec![(0, u8_t)], vec![(0, bs, plen_bs), (1, bs, vpl), (2, bs, s6)])?)?)?)?;
            let rhs_all = cp.trans_chain(&[e3_in, e4_in, a1, a2, a3, a4])?;
            let e_m = cp.app2_eq(app_c, cp.refl(magic)?, rhs_all)?;
            cp.trans_chain(&[e1, e2, e_m])?
        };

        let parse_c = cp.arena_mut().mk_const0(C_PARSE_DISK_BLK);
        let p0 = cp.app_eq(parse_c, raw_eq_s0)?;

        // Unfold PARSE_DISK_BLK s0
        let raw_rhs = parse_rhs(cp.arena_mut())?;
        let zv = cp.arena_mut().mk_fvar(0, bs);
        let b_unf = cp.beta(raw_rhs, zv)?;
        let (_, _, unf_rhs) = cp.arena().dest_eq(b_unf.concl)?;
        let pu_s = cp.arena_mut().mk_eq_typed(opt_p, mk_parse_disk_blk(cp.arena_mut(), zv), unf_rhs);
        let pu = cp.use_lemma(parse_disk_blk_unfold, pu_s, vec![], vec![(0, bs, s0)])?;

        // Helper for take/drop on `APPEND head tail` given `len_eq : LIST_LEN head = k`
        let take_c = cp.arena_mut().mk_const(C_LIST_TAKE, vec![u8_t]);
        let drop_c = cp.arena_mut().mk_const(C_LIST_DROP, vec![u8_t]);
        let tk_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let l0 = ty_list(cp.arena_mut(), tv0);
            let zx = cp.arena_mut().mk_fvar(0, l0);
            let zy = cp.arena_mut().mk_fvar(1, l0);
            cp.arena_mut().mk_eq_typed(l0, mk_list_take(cp.arena_mut(), tv0, mk_list_len(cp.arena_mut(), tv0, zx), mk_append(cp.arena_mut(), tv0, zx, zy)), zx)
        };
        let dr_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let l0 = ty_list(cp.arena_mut(), tv0);
            let zx = cp.arena_mut().mk_fvar(0, l0);
            let zy = cp.arena_mut().mk_fvar(1, l0);
            cp.arena_mut().mk_eq_typed(l0, mk_list_drop(cp.arena_mut(), tv0, mk_list_len(cp.arena_mut(), tv0, zx), mk_append(cp.arena_mut(), tv0, zx, zy)), zy)
        };
        let mut split_step = |k_eq_len: Step, head: TermId, tail: TermId, stream_eq: Step| -> Result<(Step, Step), CombError> {
            let tk = cp.trans(
                cp.app2_eq(take_c, k_eq_len, stream_eq)?,
                cp.use_lemma(lc.list_take_append_len, tk_s, vec![(0, u8_t)], vec![(0, bs, head), (1, bs, tail)])?,
            )?;
            let dr = cp.trans(
                cp.app2_eq(drop_c, k_eq_len, stream_eq)?,
                cp.use_lemma(lc.list_drop_append_len, dr_s, vec![(0, u8_t)], vec![(0, bs, head), (1, bs, tail)])?,
            )?;
            Ok((tk, dr))
        };

        let len_magic = cp.ref_thm(magic_wlog_len, cp.arena_mut().mk_eq_typed(nat, mk_list_len(cp.arena_mut(), u8_t, magic), n4));
        let l8_s = {
            let zt = cp.arena_mut().mk_fvar(0, b8);
            cp.arena_mut().mk_eq_typed(nat, mk_list_len(cp.arena_mut(), u8_t, mk_le8_to_bytes(cp.arena_mut(), zt)), n8)
        };
        let len_ep = cp.use_lemma(le8_bytes_len, l8_s, vec![], vec![(0, b8, mk_u64_to_le8(cp.arena_mut(), ve))])?;
        let len_sq = cp.use_lemma(le8_bytes_len, l8_s, vec![], vec![(0, b8, mk_u64_to_le8(cp.arena_mut(), vs))])?;
        let ld128_s = {
            let zd = cp.arena_mut().mk_fvar(0, d128);
            cp.arena_mut().mk_eq_typed(nat, mk_list_len(cp.arena_mut(), u8_t, mk_rep_digest128(cp.arena_mut(), zd)), n128)
        };
        let len_pv = cp.use_lemma(ct.digest128_len, ld128_s, vec![], vec![(0, d128, vp)])?;
        let len_dg = cp.use_lemma(ct.digest128_len, ld128_s, vec![], vec![(0, d128, vd)])?;
        let l4_s = {
            let zt = cp.arena_mut().mk_fvar(0, b4);
            cp.arena_mut().mk_eq_typed(nat, mk_list_len(cp.arena_mut(), u8_t, mk_le4_to_bytes(cp.arena_mut(), zt)), n4)
        };
        let len_pl_hdr = cp.use_lemma(le4_bytes_len, l4_s, vec![], vec![(0, b4, mk_u32_to_le4(cp.arena_mut(), mk_bv32_of_nat(cp.arena_mut(), len_pl)))])?;

        let r_s0 = cp.refl(s0)?;
        let (f_magic, r1_eq) = split_step(cp.sym(len_magic)?, magic, s1, r_s0)?;
        let (f_ep, r2_eq) = split_step(cp.sym(len_ep)?, ep_bs, s2, r1_eq)?;
        let (f_sq, r3_eq) = split_step(cp.sym(len_sq)?, sq_bs, s3, r2_eq)?;
        let (f_pv, r4_eq) = split_step(cp.sym(len_pv)?, pv_bs, s4, r3_eq)?;
        let (f_plen_bs, r5_eq) = split_step(cp.sym(len_pl_hdr)?, plen_bs, s5, r4_eq)?;

        // Decode plen = len_pl (since len_pl < BV32_MOD)
        let rt4_s = {
            let zt = cp.arena_mut().mk_fvar(0, b4);
            cp.arena_mut().mk_eq_typed(b4, mk_bytes_to_le4(cp.arena_mut(), mk_le4_to_bytes(cp.arena_mut(), zt)), zt)
        };
        let le4_u32_s = {
            let zx = cp.arena_mut().mk_fvar(0, u32_t);
            cp.arena_mut().mk_eq_typed(u32_t, mk_le4_to_u32(cp.arena_mut(), mk_u32_to_le4(cp.arena_mut(), zx)), zx)
        };
        let bv32_rep_of_s = {
            let zn = cp.arena_mut().mk_fvar(0, nat);
            cp.arena_mut().mk_eq_typed(nat, mk_bv32_rep(cp.arena_mut(), mk_bv32_of_nat(cp.arena_mut(), zn)), crate::godel_switch::mk_nat_mod(cp.arena_mut(), zn, cp.arena_mut().mk_const0(C_BV32_MOD)))
        };
        let b2l4_c = cp.arena_mut().mk_const0(C_BYTES_TO_LE4);
        let l4u_c = cp.arena_mut().mk_const0(crate::bv::C_LE4_TO_U32);
        let r32_c = cp.arena_mut().mk_const0(crate::bv::C_REP_BV32);
        let plen_bv32 = mk_bv32_of_nat(cp.arena_mut(), len_pl);
        let plen_eq_len_pl = cp.trans_chain(&[
            cp.app_eq(r32_c, cp.app_eq(l4u_c, cp.trans(cp.app_eq(b2l4_c, f_plen_bs)?, cp.use_lemma(le4_bytes_roundtrip, rt4_s, vec![], vec![(0, b4, mk_u32_to_le4(cp.arena_mut(), plen_bv32))])?)?)?)?,
            cp.app_eq(r32_c, cp.use_lemma(bv.le4_to_u32_u32_to_le4, le4_u32_s, vec![], vec![(0, u32_t, plen_bv32)])?)?,
            cp.use_lemma(bv.bv32.rep_of_nat, bv32_rep_of_s, vec![], vec![(0, nat, len_pl)])?,
            cp.nat_mod_of_lt(na, len_pl, cp.arena_mut().mk_const0(C_BV32_MOD), h_lt)?,
        ])?;

        let (f_pl, r6_eq) = split_step(plen_eq_len_pl, vpl, s6, r5_eq)?;
        let (f_dg, _) = split_step(cp.sym(len_dg)?, dig_bs, vpad, r6_eq)?;

        // Prove all 7 guard conjuncts hold!
        let len_c = cp.arena_mut().mk_const(C_LIST_LEN, vec![u8_t]);
        let g1_th = f_magic;
        let g2_th = cp.trans(cp.app_eq(len_c, f_ep)?, len_ep)?;
        let g3_th = cp.trans(cp.app_eq(len_c, f_sq)?, len_sq)?;
        let g4_th = cp.trans(cp.app_eq(len_c, f_pv)?, len_pv)?;
        let g5_th = cp.trans(cp.app_eq(len_c, f_plen_bs)?, len_pl_hdr)?;
        let g6_th = cp.trans(cp.app_eq(len_c, f_pl)?, cp.sym(plen_eq_len_pl)?)?;
        let g7_th = cp.trans(cp.app_eq(len_c, f_dg)?, len_dg)?;
        let ok_th = cp.conj(
            l,
            g1_th,
            cp.conj(
                l,
                g2_th,
                cp.conj(l, g3_th, cp.conj(l, g4_th, cp.conj(l, g5_th, cp.conj(l, g6_th, g7_th)?)?)?)?,
            )?,
        )?;

        let (_, _, pu_rhs) = cp.arena().dest_eq(pu.concl)?;
        let (c_app, else_tm) = crate::logic::dest_app(cp.arena(), pu_rhs)?;
        let (_, then_tm) = crate::logic::dest_app(cp.arena(), c_app)?;
        let cond_eq = cp_cond_of_true(cp, l, opt_p, ok_th, then_tm, else_tm)?;

        // Decode ep, sq, pv, dg back to ve, vs, vp, vd
        let rt8_s = {
            let zt = cp.arena_mut().mk_fvar(0, b8);
            cp.arena_mut().mk_eq_typed(b8, mk_bytes_to_le8(cp.arena_mut(), mk_le8_to_bytes(cp.arena_mut(), zt)), zt)
        };
        let le8_u64_s = {
            let zx = cp.arena_mut().mk_fvar(0, u64_t);
            cp.arena_mut().mk_eq_typed(u64_t, mk_le8_to_u64(cp.arena_mut(), mk_u64_to_le8(cp.arena_mut(), zx)), zx)
        };
        let ar_d128_s = {
            let zd = cp.arena_mut().mk_fvar(0, d128);
            cp.arena_mut().mk_eq_typed(d128, mk_abs_digest128(cp.arena_mut(), mk_rep_digest128(cp.arena_mut(), zd)), zd)
        };
        let b2l8_c = cp.arena_mut().mk_const0(C_BYTES_TO_LE8);
        let l8u_c = cp.arena_mut().mk_const0(crate::bv::C_LE8_TO_U64);
        let abs_d_c = cp.arena_mut().mk_const0(C_ABS_DIGEST128);

        let dec_ep = cp.trans_chain(&[
            cp.app_eq(l8u_c, cp.app_eq(b2l8_c, f_ep)?)?,
            cp.app_eq(l8u_c, cp.use_lemma(le8_bytes_roundtrip, rt8_s, vec![], vec![(0, b8, mk_u64_to_le8(cp.arena_mut(), ve))])?)?,
            cp.use_lemma(bv.le8_to_u64_u64_to_le8, le8_u64_s, vec![], vec![(0, u64_t, ve)])?,
        ])?;
        let dec_sq = cp.trans_chain(&[
            cp.app_eq(l8u_c, cp.app_eq(b2l8_c, f_sq)?)?,
            cp.app_eq(l8u_c, cp.use_lemma(le8_bytes_roundtrip, rt8_s, vec![], vec![(0, b8, mk_u64_to_le8(cp.arena_mut(), vs))])?)?,
            cp.use_lemma(bv.le8_to_u64_u64_to_le8, le8_u64_s, vec![], vec![(0, u64_t, vs)])?,
        ])?;
        let dec_pv = cp.trans(
            cp.app_eq(abs_d_c, f_pv)?,
            cp.use_lemma(ct.digest128_bij.abs_rep, ar_d128_s, vec![], vec![(0, d128, vp)])?,
        )?;
        let dec_dg = cp.trans(
            cp.app_eq(abs_d_c, f_dg)?,
            cp.use_lemma(ct.digest128_bij.abs_rep, ar_d128_s, vec![], vec![(0, d128, vd)])?,
        )?;

        let p3_ty = ty_pair(cp.arena_mut(), bs, d128);
        let p2_ty = ty_pair(cp.arena_mut(), d128, p3_ty);
        let p1_ty = ty_pair(cp.arena_mut(), u64_t, p2_ty);
        let pc3 = cp.arena_mut().mk_const(C_PAIR, vec![bs, d128]);
        let pc2 = cp.arena_mut().mk_const(C_PAIR, vec![d128, p3_ty]);
        let pc1 = cp.arena_mut().mk_const(C_PAIR, vec![u64_t, p2_ty]);
        let pc0 = cp.arena_mut().mk_const(C_PAIR, vec![u64_t, p1_ty]);
        let some_c = cp.arena_mut().mk_const(crate::godel_switch::C_SOME, vec![parsed_t]);

        let e_p3 = cp.app2_eq(pc3, f_pl, dec_dg)?;
        let e_p2 = cp.app2_eq(pc2, dec_pv, e_p3)?;
        let e_p1 = cp.app2_eq(pc1, dec_sq, e_p2)?;
        let e_p0 = cp.app2_eq(pc0, dec_ep, e_p1)?;
        let some_eq = cp.app_eq(some_c, e_p0)?;

        let _ = raw_orig;
        let full = cp.trans_chain(&[p0, pu, cond_eq, some_eq])?;
        cp.disch(l, hyp, full)
    })?;

    // 6. VERIFY_DISK_BLK h prev raw
    let verify_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let u64_t = ty_bv64(a);
        let d128 = ty_digest128(a);
        let bs = ty_bytes(a);
        let h_ty = ty_hash_fn(a);
        let parsed_t = ty_parsed_blk(a);
        let ver_t = ty_verified_blk(a);
        let opt_v = ty_option(a, ver_t);
        let p3_ty = ty_pair(a, bs, d128);
        let p2_ty = ty_pair(a, d128, p3_ty);
        let p1_ty = ty_pair(a, u64_t, p2_ty);

        let vh = a.mk_fvar(0, h_ty);
        let vprev = a.mk_fvar(1, d128);
        let vraw = a.mk_fvar(2, bs);
        let vt = a.mk_fvar(3, parsed_t);

        let ep = mk_fst(a, u64_t, p1_ty, vt);
        let r1 = mk_snd(a, u64_t, p1_ty, vt);
        let sq = mk_fst(a, u64_t, p2_ty, r1);
        let r2 = mk_snd(a, u64_t, p2_ty, r1);
        let pv = mk_fst(a, d128, p3_ty, r2);
        let r3 = mk_snd(a, d128, p3_ty, r2);
        let pl = mk_fst(a, bs, d128, r3);
        let dg = mk_snd(a, bs, d128, r3);

        let c_prev = a.mk_eq_typed(d128, pv, vprev);
        let c_dig = a.mk_eq_typed(d128, a.mk_app(vh, mk_disk_blk_preimage(a, ep, sq, pv, pl)), dg);
        let ok = mk_c_and(a, c_prev, c_dig);
        let out = mk_pair(a, u64_t, ty_pair(a, u64_t, bs), ep, mk_pair(a, u64_t, bs, sq, pl));
        let on_some = mk_lam(a, 3, parsed_t, mk_c_cond(a, opt_v, ok, mk_some(a, ver_t, out), mk_none(a, ver_t)));
        let body = mk_opt_case(a, parsed_t, opt_v, mk_parse_disk_blk(a, vraw), mk_none(a, ver_t), on_some);
        Ok(mk_lam_many(a, &[(0, h_ty), (1, d128), (2, bs)], body))
    };
    let verify_disk_blk_def = admit_def_const_safe(
        core,
        C_VERIFY_DISK_BLK,
        0,
        register_posix_disk_sigs,
        verify_rhs,
    )?;
    let verify_disk_blk_unfold = admit_unfold_safe(
        core,
        C_VERIFY_DISK_BLK,
        0,
        verify_disk_blk_def,
        |a| vec![ty_hash_fn(a), ty_digest128(a), ty_bytes(a)],
        register_posix_disk_sigs,
        verify_rhs,
    )?;

    // verify_disk_blk_encode:
    // LIST_LEN pl < BV32_MOD ==> VERIFY_DISK_BLK h prev (APPEND (ENCODE_DISK_BLK h e s prev pl) pad) = SOME (e, s, pl)
    let verify_disk_blk_encode = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let u8_t = ty_bv8(cp.arena_mut());
        let u64_t = ty_bv64(cp.arena_mut());
        let d128 = ty_digest128(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let h_ty = ty_hash_fn(cp.arena_mut());
        let parsed_t = ty_parsed_blk(cp.arena_mut());
        let ver_t = ty_verified_blk(cp.arena_mut());
        let opt_p = ty_option(cp.arena_mut(), parsed_t);
        let opt_v = ty_option(cp.arena_mut(), ver_t);
        let p3_ty = ty_pair(cp.arena_mut(), bs, d128);
        let p2_ty = ty_pair(cp.arena_mut(), d128, p3_ty);
        let p1_ty = ty_pair(cp.arena_mut(), u64_t, p2_ty);

        let vh = cp.arena_mut().mk_fvar(0, h_ty);
        let ve = cp.arena_mut().mk_fvar(1, u64_t);
        let vs = cp.arena_mut().mk_fvar(2, u64_t);
        let vp = cp.arena_mut().mk_fvar(3, d128);
        let vpl = cp.arena_mut().mk_fvar(4, bs);
        let vpad = cp.arena_mut().mk_fvar(5, bs);

        let len_pl = mk_list_len(cp.arena_mut(), u8_t, vpl);
        let hyp = mk_nat_lt(cp.arena_mut(), len_pl, cp.arena_mut().mk_const0(C_BV32_MOD));
        let h_lt = cp.assume(hyp);

        let dig = cp.arena_mut().mk_app(vh, mk_disk_blk_preimage(cp.arena_mut(), ve, vs, vp, vpl));
        let enc_tm = mk_encode_disk_blk(cp.arena_mut(), vh, ve, vs, vp, vpl);
        let frm_tm = mk_disk_blk_frame(cp.arena_mut(), ve, vs, vp, vpl, dig);
        let raw_enc = mk_append(cp.arena_mut(), u8_t, enc_tm, vpad);
        let raw_frm = mk_append(cp.arena_mut(), u8_t, frm_tm, vpad);

        let ue = cp.ref_thm(encode_disk_blk_unfold, cp.arena_mut().mk_eq_typed(bs, enc_tm, frm_tm));
        let app_c = cp.arena_mut().mk_const(C_APPEND, vec![u8_t]);
        let r_pad = cp.refl(vpad)?;
        let raw_eq = cp.app2_eq(app_c, ue, r_pad)?;
        let ver_hp = {
            let c = cp.arena_mut().mk_const0(C_VERIFY_DISK_BLK);
            mk_app2(cp.arena_mut(), c, vh, vp)
        };
        let s0 = cp.app_eq(ver_hp, raw_eq)?;

        // Unfold VERIFY_DISK_BLK h vp raw_frm
        let ver_rhs = verify_rhs(cp.arena_mut())?;
        let z0 = cp.arena_mut().mk_fvar(0, h_ty);
        let z1 = cp.arena_mut().mk_fvar(1, d128);
        let z2 = cp.arena_mut().mk_fvar(2, bs);
        let b_unf = cp.beta_reduce_n(ver_rhs, &[z0, z1, z2])?;
        let (_, _, unf_body) = cp.arena().dest_eq(b_unf.concl)?;
        let vu_s = cp.arena_mut().mk_eq_typed(opt_v, mk_verify_disk_blk(cp.arena_mut(), z0, z1, z2), unf_body);
        let vu = cp.use_lemma(verify_disk_blk_unfold, vu_s, vec![], vec![(0, h_ty, vh), (1, d128, vp), (2, bs, raw_frm)])?;
        let (_, _, vu_rhs) = cp.arena().dest_eq(vu.concl)?;
        let (oc_2, on_some) = crate::logic::dest_app(cp.arena(), vu_rhs)?;
        let (_, on_none) = crate::logic::dest_app(cp.arena(), oc_2)?;

        // Apply parse_disk_blk_frame
        let tup = mk_pair(
            cp.arena_mut(),
            u64_t,
            p1_ty,
            ve,
            mk_pair(
                cp.arena_mut(),
                u64_t,
                p2_ty,
                vs,
                mk_pair(cp.arena_mut(), d128, p3_ty, vp, mk_pair(cp.arena_mut(), bs, d128, vpl, dig)),
            ),
        );
        let pfrm_s = {
            let ze = cp.arena_mut().mk_fvar(0, u64_t);
            let zs = cp.arena_mut().mk_fvar(1, u64_t);
            let zp = cp.arena_mut().mk_fvar(2, d128);
            let zpl = cp.arena_mut().mk_fvar(3, bs);
            let zd = cp.arena_mut().mk_fvar(4, d128);
            let zpad = cp.arena_mut().mk_fvar(5, bs);
            let zh = mk_nat_lt(cp.arena_mut(), mk_list_len(cp.arena_mut(), u8_t, zpl), cp.arena_mut().mk_const0(C_BV32_MOD));
            let zt = mk_pair(
                cp.arena_mut(),
                u64_t,
                p1_ty,
                ze,
                mk_pair(cp.arena_mut(), u64_t, p2_ty, zs, mk_pair(cp.arena_mut(), d128, p3_ty, zp, mk_pair(cp.arena_mut(), bs, d128, zpl, zd))),
            );
            mk_c_imp(
                cp.arena_mut(),
                zh,
                cp.arena_mut().mk_eq_typed(
                    opt_p,
                    mk_parse_disk_blk(cp.arena_mut(), mk_append(cp.arena_mut(), u8_t, mk_disk_blk_frame(cp.arena_mut(), ze, zs, zp, zpl, zd), zpad)),
                    mk_some(cp.arena_mut(), parsed_t, zt),
                ),
            )
        };
        let pfrm_imp = cp.use_lemma(
            parse_disk_blk_frame,
            pfrm_s,
            vec![],
            vec![(0, u64_t, ve), (1, u64_t, vs), (2, d128, vp), (3, bs, vpl), (4, d128, dig), (5, bs, vpad)],
        )?;
        let pfrm = cp.mp(l, pfrm_imp, h_lt)?;

        let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![parsed_t, opt_v]);
        let r_on = cp.refl(on_none)?;
        let r_os = cp.refl(on_some)?;
        let s1 = cp.app_many_eq(oc_c, &[pfrm, r_on, r_os])?;
        let s2 = cp_opt_case_some(cp, na, parsed_t, opt_v, tup, on_none, on_some)?;
        let s3 = cp.beta(on_some, tup)?;

        // Project fields of `tup`
        let t3 = mk_pair(cp.arena_mut(), bs, d128, vpl, dig);
        let t2 = mk_pair(cp.arena_mut(), d128, p3_ty, vp, t3);
        let t1 = mk_pair(cp.arena_mut(), u64_t, p2_ty, vs, t2);
        let pr_ep = cp.fst_pair(l, u64_t, p1_ty, ve, t1)?;
        let pr_r1 = cp.snd_pair(l, u64_t, p1_ty, ve, t1)?;
        let pr_sq = cp.trans(cp.app_eq(cp.arena_mut().mk_const(crate::logic::C_FST, vec![u64_t, p2_ty]), pr_r1)?, cp.fst_pair(l, u64_t, p2_ty, vs, t2)?)?;
        let pr_r2 = cp.trans(cp.app_eq(cp.arena_mut().mk_const(crate::logic::C_SND, vec![u64_t, p2_ty]), pr_r1)?, cp.snd_pair(l, u64_t, p2_ty, vs, t2)?)?;
        let pr_pv = cp.trans(cp.app_eq(cp.arena_mut().mk_const(crate::logic::C_FST, vec![d128, p3_ty]), pr_r2)?, cp.fst_pair(l, d128, p3_ty, vp, t3)?)?;
        let pr_r3 = cp.trans(cp.app_eq(cp.arena_mut().mk_const(crate::logic::C_SND, vec![d128, p3_ty]), pr_r2)?, cp.snd_pair(l, d128, p3_ty, vp, t3)?)?;
        let pr_pl = cp.trans(cp.app_eq(cp.arena_mut().mk_const(crate::logic::C_FST, vec![bs, d128]), pr_r3)?, cp.fst_pair(l, bs, d128, vpl, dig)?)?;
        let pr_dg = cp.trans(cp.app_eq(cp.arena_mut().mk_const(crate::logic::C_SND, vec![bs, d128]), pr_r3)?, cp.snd_pair(l, bs, d128, vpl, dig)?)?;

        let pre_c = cp.arena_mut().mk_const0(C_DISK_BLK_PREIMAGE);
        let pre_eq = cp.app_many_eq(pre_c, &[pr_ep, pr_sq, pr_pv, pr_pl])?;
        let h_pre_eq = cp.app_eq(vh, pre_eq)?;
        let c_dig_th = cp.trans(h_pre_eq, cp.sym(pr_dg)?)?;
        let ok_th = cp.conj(l, pr_pv, c_dig_th)?;

        let (_, _, s3_rhs) = cp.arena().dest_eq(s3.concl)?;
        let (ca, el) = crate::logic::dest_app(cp.arena(), s3_rhs)?;
        let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
        let s4 = cp_cond_of_true(cp, l, opt_v, ok_th, th, el)?;

        let p_sb = ty_pair(cp.arena_mut(), u64_t, bs);
        let pc_sb = cp.arena_mut().mk_const(C_PAIR, vec![u64_t, bs]);
        let pc_esb = cp.arena_mut().mk_const(C_PAIR, vec![u64_t, p_sb]);
        let some_v = cp.arena_mut().mk_const(crate::godel_switch::C_SOME, vec![ver_t]);
        let s5 = cp.app_eq(some_v, cp.app2_eq(pc_esb, pr_ep, cp.app2_eq(pc_sb, pr_sq, pr_pl)?)?)?;

        let _ = raw_enc;
        let full = cp.trans_chain(&[s0, vu, s1, s2, s3, s4, s5])?;
        cp.disch(l, hyp, full)
    })?;

    // verify_disk_blk_corrupt_none:
    // Under COLLISION_FREE_ON h seen, if orig_pre ∈ seen and raw' either fails parsing
    // OR parses to (e', s', pv', pl', dg') with (pv' = prev ∧ dg' = h orig_pre ==> pre' ∈ seen ∧ ¬(pre' = orig_pre))
    // OR (pv' = prev ∧ pre' = orig_pre ==> ¬(dg' = h orig_pre)), then VERIFY_DISK_BLK h prev raw' = NONE!
    let verify_disk_blk_corrupt_none = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let u64_t = ty_bv64(cp.arena_mut());
        let d128 = ty_digest128(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let h_ty = ty_hash_fn(cp.arena_mut());
        let seen_ty = ty_list(cp.arena_mut(), bs);
        let parsed_t = ty_parsed_blk(cp.arena_mut());
        let ver_t = ty_verified_blk(cp.arena_mut());
        let opt_p = ty_option(cp.arena_mut(), parsed_t);
        let opt_v = ty_option(cp.arena_mut(), ver_t);
        let p3_ty = ty_pair(cp.arena_mut(), bs, d128);
        let p2_ty = ty_pair(cp.arena_mut(), d128, p3_ty);
        let p1_ty = ty_pair(cp.arena_mut(), u64_t, p2_ty);

        let vh = cp.arena_mut().mk_fvar(0, h_ty);
        let vseen = cp.arena_mut().mk_fvar(1, seen_ty);
        let vprev = cp.arena_mut().mk_fvar(2, d128);
        let vorig = cp.arena_mut().mk_fvar(3, bs);
        let vraw = cp.arena_mut().mk_fvar(4, bs);
        let vt = cp.arena_mut().mk_fvar(5, parsed_t);

        let cf_tm = mk_collision_free_on(cp.arena_mut(), vh, vseen);
        let m_orig = mk_list_mem(cp.arena_mut(), bs, vorig, vseen);

        // Corruption condition: for any parsed tuple t = (ep, sq, pv, pl, dg),
        //   PARSE_DISK_BLK raw = SOME t ==>
        //     (¬(pv = prev)) ∨ (¬(dg = h orig) ∧ pre(t) = orig) ∨ (dg = h orig ∧ MEM pre(t) seen ∧ ¬(pre(t) = orig))
        let mk_t_fields = |a: &mut HolArena, t: TermId| -> (TermId, TermId, TermId, TermId, TermId, TermId) {
            let ep = mk_fst(a, u64_t, p1_ty, t);
            let r1 = mk_snd(a, u64_t, p1_ty, t);
            let sq = mk_fst(a, u64_t, p2_ty, r1);
            let r2 = mk_snd(a, u64_t, p2_ty, r1);
            let pv = mk_fst(a, d128, p3_ty, r2);
            let r3 = mk_snd(a, d128, p3_ty, r2);
            let pl = mk_fst(a, bs, d128, r3);
            let dg = mk_snd(a, bs, d128, r3);
            let pre = mk_disk_blk_preimage(a, ep, sq, pv, pl);
            (ep, sq, pv, pl, dg, pre)
        };
        let (_, _, pv_t, _, dg_t, pre_t) = mk_t_fields(cp.arena_mut(), vt);
        let h_orig = cp.arena_mut().mk_app(vh, vorig);
        let p_eq_st = cp.arena_mut().mk_eq_typed(opt_p, mk_parse_disk_blk(cp.arena_mut(), vraw), mk_some(cp.arena_mut(), parsed_t, vt));
        let c_bad_prev = mk_c_not(cp.arena_mut(), cp.arena_mut().mk_eq_typed(d128, pv_t, vprev));
        let c_bad_dig = mk_c_and(
            cp.arena_mut(),
            mk_c_not(cp.arena_mut(), cp.arena_mut().mk_eq_typed(d128, dg_t, h_orig)),
            cp.arena_mut().mk_eq_typed(bs, pre_t, vorig),
        );
        let c_bad_pre = mk_c_and(
            cp.arena_mut(),
            cp.arena_mut().mk_eq_typed(d128, dg_t, h_orig),
            mk_c_and(
                cp.arena_mut(),
                mk_list_mem(cp.arena_mut(), bs, pre_t, vseen),
                mk_c_not(cp.arena_mut(), cp.arena_mut().mk_eq_typed(bs, pre_t, vorig)),
            ),
        );
        let corrupt_cond = mk_c_forall(
            cp.arena_mut(),
            5,
            parsed_t,
            mk_c_imp(cp.arena_mut(), p_eq_st, mk_c_or(cp.arena_mut(), c_bad_prev, mk_c_or(cp.arena_mut(), c_bad_dig, c_bad_pre))),
        );

        let h_cf = cp.assume(cf_tm);
        let h_mo = cp.assume(m_orig);
        let h_cc = cp.assume(corrupt_cond);

        // Unfold VERIFY_DISK_BLK h vprev vraw
        let ver_rhs = verify_rhs(cp.arena_mut())?;
        let z0 = cp.arena_mut().mk_fvar(0, h_ty);
        let z1 = cp.arena_mut().mk_fvar(1, d128);
        let z2 = cp.arena_mut().mk_fvar(2, bs);
        let b_unf = cp.beta_reduce_n(ver_rhs, &[z0, z1, z2])?;
        let (_, _, unf_body) = cp.arena().dest_eq(b_unf.concl)?;
        let vu_s = cp.arena_mut().mk_eq_typed(opt_v, mk_verify_disk_blk(cp.arena_mut(), z0, z1, z2), unf_body);
        let vu = cp.use_lemma(verify_disk_blk_unfold, vu_s, vec![], vec![(0, h_ty, vh), (1, d128, vprev), (2, bs, vraw)])?;
        let (_, _, vu_rhs) = cp.arena().dest_eq(vu.concl)?;
        let (oc_2, on_some) = crate::logic::dest_app(cp.arena(), vu_rhs)?;
        let (_, on_none) = crate::logic::dest_app(cp.arena(), oc_2)?;
        let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![parsed_t, opt_v]);

        // Case split on PARSE_DISK_BLK vraw via opt_cases
        let parsed_raw = mk_parse_disk_blk(cp.arena_mut(), vraw);
        let oc_disj = cp_opt_cases(cp, na, parsed_t, parsed_raw)?;
        let h_none_tm = cp.arena_mut().mk_eq_typed(opt_p, parsed_raw, mk_none(cp.arena_mut(), parsed_t));
        let h_ex_tm = mk_c_exists(cp.arena_mut(), 5, parsed_t, p_eq_st);

        // Case 1: PARSE_DISK_BLK vraw = NONE -> VERIFY_DISK_BLK = NONE
        let br_none = {
            let hn = cp.assume(h_none_tm);
            let r_on = cp.refl(on_none)?;
            let r_os = cp.refl(on_some)?;
            let s1 = cp.app_many_eq(oc_c, &[hn, r_on, r_os])?;
            let s2 = cp_opt_case_none(cp, na, parsed_t, opt_v, on_none, on_some)?;
            let eq = cp.trans_chain(&[vu, s1, s2])?;
            cp.disch(l, h_none_tm, eq)?
        };

        // Case 2: ∃ t. PARSE_DISK_BLK vraw = SOME t
        let br_some = {
            let h_ex = cp.assume(h_ex_tm);
            let h_st = cp.assume(p_eq_st);
            let r_on = cp.refl(on_none)?;
            let r_os = cp.refl(on_some)?;
            let s1 = cp.app_many_eq(oc_c, &[h_st, r_on, r_os])?;
            let s2 = cp_opt_case_some(cp, na, parsed_t, opt_v, vt, on_none, on_some)?;
            let s3 = cp.beta(on_some, vt)?;
            let (_, _, s3_rhs) = cp.arena().dest_eq(s3.concl)?;
            let (ca, el) = crate::logic::dest_app(cp.arena(), s3_rhs)?;
            let (ca2, th) = crate::logic::dest_app(cp.arena(), ca)?;
            let (_, ok_tm) = crate::logic::dest_app(cp.arena(), ca2)?;

            // Show ¬ok_tm from h_cc instantiated at vt
            let disj3 = cp.mp(l, cp.forall_elim(l, h_cc, vt)?, h_st)?;
            let h_ok = cp.assume(ok_tm);
            let ok_pv = cp.conj_l(l, h_ok)?; // pv_t = vprev
            let ok_dg = cp.conj_r(l, h_ok)?; // h pre_t = dg_t

            let cf_neq_s = {
                let zh = cp.arena_mut().mk_fvar(0, h_ty);
                let zs = cp.arena_mut().mk_fvar(1, seen_ty);
                let zx = cp.arena_mut().mk_fvar(2, bs);
                let zy = cp.arena_mut().mk_fvar(3, bs);
                mk_c_imp(
                    cp.arena_mut(),
                    mk_collision_free_on(cp.arena_mut(), zh, zs),
                    mk_c_imp(
                        cp.arena_mut(),
                        mk_list_mem(cp.arena_mut(), bs, zx, zs),
                        mk_c_imp(
                            cp.arena_mut(),
                            mk_list_mem(cp.arena_mut(), bs, zy, zs),
                            mk_c_imp(
                                cp.arena_mut(),
                                mk_c_not(cp.arena_mut(), cp.arena_mut().mk_eq_typed(bs, zx, zy)),
                                mk_c_not(cp.arena_mut(), cp.arena_mut().mk_eq_typed(d128, cp.arena_mut().mk_app(zh, zx), cp.arena_mut().mk_app(zh, zy))),
                            ),
                        ),
                    ),
                )
            };

            let b_prev = {
                let h = cp.assume(c_bad_prev);
                let fls = cp.not_elim(l, h, ok_pv)?;
                cp.disch(l, c_bad_prev, fls)?
            };
            let b_dig_pre = {
                let h2 = cp.assume(mk_c_or(cp.arena_mut(), c_bad_dig, c_bad_pre));
                let bd = {
                    let h = cp.assume(c_bad_dig);
                    let neq_d = cp.conj_l(l, h)?;
                    let eq_pre = cp.conj_r(l, h)?;
                    let h_eq = cp.app_eq(vh, eq_pre)?; // h pre_t = h vorig
                    let dg_eq_ho = cp.trans(cp.sym(ok_dg)?, h_eq)?;
                    let fls = cp.not_elim(l, neq_d, dg_eq_ho)?;
                    cp.disch(l, c_bad_dig, fls)?
                };
                let bp = {
                    let h = cp.assume(c_bad_pre);
                    let eq_dg = cp.conj_l(l, h)?;
                    let rest = cp.conj_r(l, h)?;
                    let m_pre = cp.conj_l(l, rest)?;
                    let neq_pre = cp.conj_r(l, rest)?;
                    let cf_inst = cp.use_lemma(
                        ct.collision_free_on_neq,
                        cf_neq_s,
                        vec![],
                        vec![(0, h_ty, vh), (1, seen_ty, vseen), (2, bs, pre_t), (3, bs, vorig)],
                    )?;
                    let neq_h = cp.mp_many(l, cf_inst, &[h_cf, m_pre, h_mo, neq_pre])?;
                    let eq_h = cp.trans(ok_dg, eq_dg)?;
                    let fls = cp.not_elim(l, neq_h, eq_h)?;
                    cp.disch(l, c_bad_pre, fls)?
                };
                let fls = cp.or_elim(l, h2, bd, bp)?;
                cp.disch(l, mk_c_or(cp.arena_mut(), c_bad_dig, c_bad_pre), fls)?
            };
            let fls_all = cp.or_elim(l, disj3, b_prev, b_dig_pre)?;
            let not_ok = cp.not_intro(l, ok_tm, fls_all)?;
            let s4 = cp_cond_of_false(cp, l, opt_v, not_ok, th, el)?;
            let eq = cp.trans_chain(&[vu, s1, s2, s3, s4])?;
            let ex_e = cp.exists_elim(l, h_ex, 5, parsed_t, eq)?;
            cp.disch(l, h_ex_tm, ex_e)?
        };

        let res = cp.or_elim(l, oc_disj, br_none, br_some)?;
        cp.disch_many(l, &[cf_tm, m_orig, corrupt_cond], res)
    })?;

    // 7. FailEvent constants (req_tag = 0x10 LogFault, distinct err_codes 1..5)
    let mk_ev_def = |core: &mut Core, cid: u32, err_code: u128| -> Result<Hash, CombError> {
        admit_def_const_safe(core, cid, 0, register_posix_disk_sigs, |a| {
            let u8_t = ty_bv8(a);
            let step = mk_bv64_zero(a);
            let tag = mk_bv8_of_nat(a, mk_nat_numeral(a, 0x10));
            let err = mk_bv32_of_nat(a, mk_nat_numeral(a, err_code));
            let raw = mk_nil(a, u8_t);
            Ok(mk_fail_event(a, step, tag, err, raw))
        })
    };
    let ev_missing_def = mk_ev_def(core, C_EV_MISSING, 1)?;
    let ev_empty_def = mk_ev_def(core, C_EV_EMPTY, 2)?;
    let ev_corrupt_def = mk_ev_def(core, C_EV_CORRUPT, 3)?;
    let ev_wal_torn_def = mk_ev_def(core, C_EV_WAL_TORN, 4)?;
    let ev_wal_seq_def = mk_ev_def(core, C_EV_WAL_SEQ, 5)?;

    // 8. RECOVERY_LOAD h prev d dir name -> Pair (Option VerifiedBlk) PosixDisk
    let recovery_load_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let d128 = ty_digest128(a);
        let bs = ty_bytes(a);
        let s4k = ty_sector4k(a);
        let disk = ty_posix_disk(a);
        let h_ty = ty_hash_fn(a);
        let ver_t = ty_verified_blk(a);
        let opt_v = ty_option(a, ver_t);
        let res_ty = ty_pair(a, opt_v, disk);

        let vh = a.mk_fvar(0, h_ty);
        let vprev = a.mk_fvar(1, d128);
        let vd = a.mk_fvar(2, disk);
        let vdir = a.mk_fvar(3, nat);
        let vname = a.mk_fvar(4, bs);
        let vino = a.mk_fvar(5, nat);
        let vsec = a.mk_fvar(6, s4k);
        let vv = a.mk_fvar(7, ver_t);

        let key = mk_pair(a, nat, bs, vdir, vname);
        let dir_opt = a.mk_app(mk_disk_durable_dir(a, vd), key);
        let on_missing = mk_pair(a, opt_v, disk, mk_none(a, ver_t), mk_disk_log_fault(a, vd, a.mk_const0(C_EV_MISSING)));
        let on_empty = mk_pair(a, opt_v, disk, mk_none(a, ver_t), mk_disk_log_fault(a, vd, a.mk_const0(C_EV_EMPTY)));
        let on_corrupt = mk_pair(a, opt_v, disk, mk_none(a, ver_t), mk_disk_log_fault(a, vd, a.mk_const0(C_EV_CORRUPT)));
        let on_val = mk_lam(a, 7, ver_t, mk_pair(a, opt_v, disk, mk_some(a, ver_t, vv), vd));
        let ver_res = mk_verify_disk_blk(a, vh, vprev, mk_sector4k_to_bytes(a, vsec));
        let on_sec = mk_lam(a, 6, s4k, mk_opt_case(a, ver_t, res_ty, ver_res, on_corrupt, on_val));
        let sec0_opt = mk_list_nth(a, s4k, a.mk_app(mk_disk_durable_inodes(a, vd), vino), mk_nat_zero(a));
        let on_ino = mk_lam(a, 5, nat, mk_opt_case(a, s4k, res_ty, sec0_opt, on_empty, on_sec));
        let body = mk_opt_case(a, nat, res_ty, dir_opt, on_missing, on_ino);
        Ok(mk_lam_many(a, &[(0, h_ty), (1, d128), (2, disk), (3, nat), (4, bs)], body))
    };
    let recovery_load_def = admit_def_const_safe(
        core,
        C_RECOVERY_LOAD,
        0,
        register_posix_disk_sigs,
        recovery_load_rhs,
    )?;
    let recovery_load_unfold = admit_unfold_safe(
        core,
        C_RECOVERY_LOAD,
        0,
        recovery_load_def,
        |a| vec![ty_hash_fn(a), ty_digest128(a), ty_posix_disk(a), ty_nat(a), ty_bytes(a)],
        register_posix_disk_sigs,
        recovery_load_rhs,
    )?;

    let recovery_load_val_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let d128 = ty_digest128(a);
        let bs = ty_bytes(a);
        let disk = ty_posix_disk(a);
        let h_ty = ty_hash_fn(a);
        let opt_v = ty_option(a, ty_verified_blk(a));
        let vh = a.mk_fvar(0, h_ty);
        let vprev = a.mk_fvar(1, d128);
        let vd = a.mk_fvar(2, disk);
        let vdir = a.mk_fvar(3, nat);
        let vname = a.mk_fvar(4, bs);
        let body = mk_fst(a, opt_v, disk, mk_recovery_load(a, vh, vprev, vd, vdir, vname));
        Ok(mk_lam_many(a, &[(0, h_ty), (1, d128), (2, disk), (3, nat), (4, bs)], body))
    };
    let recovery_load_val_def = admit_def_const_safe(
        core,
        C_RECOVERY_LOAD_VAL,
        0,
        register_posix_disk_sigs,
        recovery_load_val_rhs,
    )?;
    let recovery_load_val_unfold = admit_unfold_safe(
        core,
        C_RECOVERY_LOAD_VAL,
        0,
        recovery_load_val_def,
        |a| vec![ty_hash_fn(a), ty_digest128(a), ty_posix_disk(a), ty_nat(a), ty_bytes(a)],
        register_posix_disk_sigs,
        recovery_load_val_rhs,
    )?;

    let recovery_load_disk_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let d128 = ty_digest128(a);
        let bs = ty_bytes(a);
        let disk = ty_posix_disk(a);
        let h_ty = ty_hash_fn(a);
        let opt_v = ty_option(a, ty_verified_blk(a));
        let vh = a.mk_fvar(0, h_ty);
        let vprev = a.mk_fvar(1, d128);
        let vd = a.mk_fvar(2, disk);
        let vdir = a.mk_fvar(3, nat);
        let vname = a.mk_fvar(4, bs);
        let body = mk_snd(a, opt_v, disk, mk_recovery_load(a, vh, vprev, vd, vdir, vname));
        Ok(mk_lam_many(a, &[(0, h_ty), (1, d128), (2, disk), (3, nat), (4, bs)], body))
    };
    let recovery_load_disk_def = admit_def_const_safe(
        core,
        C_RECOVERY_LOAD_DISK,
        0,
        register_posix_disk_sigs,
        recovery_load_disk_rhs,
    )?;
    let recovery_load_disk_unfold = admit_unfold_safe(
        core,
        C_RECOVERY_LOAD_DISK,
        0,
        recovery_load_disk_def,
        |a| vec![ty_hash_fn(a), ty_digest128(a), ty_posix_disk(a), ty_nat(a), ty_bytes(a)],
        register_posix_disk_sigs,
        recovery_load_disk_rhs,
    )?;

    // 9. WAL_SCAN & WAL_RECOVER
    let wal_scan_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let u64_t = ty_bv64(a);
        let d128 = ty_digest128(a);
        let bs = ty_bytes(a);
        let s4k = ty_sector4k(a);
        let ls4k = ty_list(a, s4k);
        let disk = ty_posix_disk(a);
        let h_ty = ty_hash_fn(a);
        let ver_t = ty_verified_blk(a);
        let lver = ty_list(a, ver_t);
        let res_ty = ty_pair(a, lver, disk);
        let acc_ty = ty_fun_many(a, &[d128, u64_t, disk], res_ty);
        let p_sb = ty_pair(a, u64_t, bs);

        let vh = a.mk_fvar(0, h_ty);
        let vsecs = a.mk_fvar(1, ls4k);
        let vp = a.mk_fvar(2, d128);
        let vseq = a.mk_fvar(3, u64_t);
        let vd = a.mk_fvar(4, disk);

        let vsec = a.mk_fvar(5, s4k);
        let vrec = a.mk_fvar(6, acc_ty);
        let vp2 = a.mk_fvar(7, d128);
        let vseq2 = a.mk_fvar(8, u64_t);
        let vd2 = a.mk_fvar(9, disk);
        let vv = a.mk_fvar(10, ver_t);

        let base = mk_lam_many(a, &[(7, d128), (8, u64_t), (9, disk)], mk_pair(a, lver, disk, mk_nil(a, ver_t), vd2));
        let on_torn = mk_pair(a, lver, disk, mk_nil(a, ver_t), mk_disk_log_fault(a, vd2, a.mk_const0(C_EV_WAL_TORN)));
        let on_seq_bad = mk_pair(a, lver, disk, mk_nil(a, ver_t), mk_disk_log_fault(a, vd2, a.mk_const0(C_EV_WAL_SEQ)));

        let v_ep = mk_fst(a, u64_t, p_sb, vv);
        let v_r = mk_snd(a, u64_t, p_sb, vv);
        let v_sq = mk_fst(a, u64_t, bs, v_r);
        let v_pl = mk_snd(a, u64_t, bs, v_r);
        let next_p = a.mk_app(vh, mk_disk_blk_preimage(a, v_ep, v_sq, vp2, v_pl));
        let next_s = mk_bv64_add(a, vseq2, mk_bv64_one(a));
        let rec_res = mk_app3(a, vrec, next_p, next_s, vd2);
        let on_good = mk_pair(
            a,
            lver,
            disk,
            mk_cons(a, ver_t, vv, mk_fst(a, lver, disk, rec_res)),
            mk_snd(a, lver, disk, rec_res),
        );
        let on_some = mk_lam(
            a,
            10,
            ver_t,
            mk_c_cond(a, res_ty, a.mk_eq_typed(u64_t, v_sq, vseq2), on_good, on_seq_bad),
        );
        let ver_sec = mk_verify_disk_blk(a, vh, vp2, mk_sector4k_to_bytes(a, vsec));
        let step_body = mk_opt_case(a, ver_t, res_ty, ver_sec, on_torn, on_some);
        let step = mk_lam_many(a, &[(5, s4k), (6, acc_ty), (7, d128), (8, u64_t), (9, disk)], step_body);
        let fld = mk_list_fold(a, s4k, acc_ty, base, step, vsecs);
        let body = mk_app3(a, fld, vp, vseq, vd);
        Ok(mk_lam_many(a, &[(0, h_ty), (1, ls4k), (2, d128), (3, u64_t), (4, disk)], body))
    };
    let wal_scan_def =
        admit_def_const_safe(core, C_WAL_SCAN, 0, register_posix_disk_sigs, wal_scan_rhs)?;
    let wal_scan_unfold = admit_unfold_safe(
        core,
        C_WAL_SCAN,
        0,
        wal_scan_def,
        |a| {
            vec![
                ty_hash_fn(a),
                ty_list(a, ty_sector4k(a)),
                ty_digest128(a),
                ty_bv64(a),
                ty_posix_disk(a),
            ]
        },
        register_posix_disk_sigs,
        wal_scan_rhs,
    )?;

    let wal_scan_nil = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let u64_t = ty_bv64(cp.arena_mut());
        let d128 = ty_digest128(cp.arena_mut());
        let s4k = ty_sector4k(cp.arena_mut());
        let ls4k = ty_list(cp.arena_mut(), s4k);
        let disk = ty_posix_disk(cp.arena_mut());
        let h_ty = ty_hash_fn(cp.arena_mut());
        let ver_t = ty_verified_blk(cp.arena_mut());
        let lver = ty_list(cp.arena_mut(), ver_t);
        let res_ty = ty_pair(cp.arena_mut(), lver, disk);
        let acc_ty = ty_fun_many(cp.arena_mut(), &[d128, u64_t, disk], res_ty);

        let vh = cp.arena_mut().mk_fvar(0, h_ty);
        let vsecs = cp.arena_mut().mk_fvar(1, ls4k);
        let vp = cp.arena_mut().mk_fvar(2, d128);
        let vseq = cp.arena_mut().mk_fvar(3, u64_t);
        let vd = cp.arena_mut().mk_fvar(4, disk);
        let nil_s = mk_nil(cp.arena_mut(), s4k);

        let raw_rhs = wal_scan_rhs(cp.arena_mut())?;
        let b_unf = cp.beta_reduce_n(raw_rhs, &[vh, vsecs, vp, vseq, vd])?;
        let (_, _, unf_rhs) = cp.arena().dest_eq(b_unf.concl)?;
        let ws_u_s = cp.arena_mut().mk_eq_typed(res_ty, mk_wal_scan(cp.arena_mut(), vh, vsecs, vp, vseq, vd), unf_rhs);
        let u = cp.use_lemma(wal_scan_unfold, ws_u_s, vec![], vec![(1, ls4k, nil_s)])?;
        let (_, _, u_rhs) = cp.arena().dest_eq(u.concl)?;
        let (a2, _) = crate::logic::dest_app(cp.arena(), u_rhs)?;
        let (a1, _) = crate::logic::dest_app(cp.arena(), a2)?;
        let (fld_tm, _) = crate::logic::dest_app(cp.arena(), a1)?;
        let (f2, _) = crate::logic::dest_app(cp.arena(), fld_tm)?;
        let (f1, step_tm) = crate::logic::dest_app(cp.arena(), f2)?;
        let (_, base_tm) = crate::logic::dest_app(cp.arena(), f1)?;
        let fnil = cp_list_fold_nil(cp, nl, s4k, acc_ty, base_tm, step_tm)?;
        let s1 = cp.mk_comb(cp.mk_comb(cp.mk_comb(fnil, cp.refl(vp)?)?, cp.refl(vseq)?)?, cp.refl(vd)?)?;
        let s2 = cp.beta_reduce_n(base_tm, &[vp, vseq, vd])?;
        cp.trans_chain(&[u, s1, s2])
    })?;

    let wal_scan_cons = admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let u64_t = ty_bv64(cp.arena_mut());
        let d128 = ty_digest128(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let s4k = ty_sector4k(cp.arena_mut());
        let ls4k = ty_list(cp.arena_mut(), s4k);
        let disk = ty_posix_disk(cp.arena_mut());
        let h_ty = ty_hash_fn(cp.arena_mut());
        let ver_t = ty_verified_blk(cp.arena_mut());
        let lver = ty_list(cp.arena_mut(), ver_t);
        let res_ty = ty_pair(cp.arena_mut(), lver, disk);
        let acc_ty = ty_fun_many(cp.arena_mut(), &[d128, u64_t, disk], res_ty);
        let p_sb = ty_pair(cp.arena_mut(), u64_t, bs);

        let vh = cp.arena_mut().mk_fvar(0, h_ty);
        let vsecs = cp.arena_mut().mk_fvar(1, ls4k);
        let vp = cp.arena_mut().mk_fvar(2, d128);
        let vseq = cp.arena_mut().mk_fvar(3, u64_t);
        let vd = cp.arena_mut().mk_fvar(4, disk);
        let vhd = cp.arena_mut().mk_fvar(11, s4k);
        let vtl = cp.arena_mut().mk_fvar(12, ls4k);
        let vv = cp.arena_mut().mk_fvar(10, ver_t);

        let raw_rhs = wal_scan_rhs(cp.arena_mut())?;
        let b_unf = cp.beta_reduce_n(raw_rhs, &[vh, vsecs, vp, vseq, vd])?;
        let (_, _, unf_rhs) = cp.arena().dest_eq(b_unf.concl)?;
        let ws_u_s = cp.arena_mut().mk_eq_typed(res_ty, mk_wal_scan(cp.arena_mut(), vh, vsecs, vp, vseq, vd), unf_rhs);
        let cht = mk_cons(cp.arena_mut(), s4k, vhd, vtl);
        let u1 = cp.use_lemma(wal_scan_unfold, ws_u_s, vec![], vec![(1, ls4k, cht)])?;
        let (_, _, u1_rhs) = cp.arena().dest_eq(u1.concl)?;
        let (a2, _) = crate::logic::dest_app(cp.arena(), u1_rhs)?;
        let (a1, _) = crate::logic::dest_app(cp.arena(), a2)?;
        let (fld_tm, _) = crate::logic::dest_app(cp.arena(), a1)?;
        let (f2, _) = crate::logic::dest_app(cp.arena(), fld_tm)?;
        let (f1, step_tm) = crate::logic::dest_app(cp.arena(), f2)?;
        let (_, base_tm) = crate::logic::dest_app(cp.arena(), f1)?;
        let fc = cp_list_fold_cons(cp, nl, s4k, acc_ty, base_tm, step_tm, vhd, vtl)?;
        let s1 = cp.mk_comb(cp.mk_comb(cp.mk_comb(fc, cp.refl(vp)?)?, cp.refl(vseq)?)?, cp.refl(vd)?)?;
        let fld_tl = mk_list_fold(cp.arena_mut(), s4k, acc_ty, base_tm, step_tm, vtl);
        let s2 = cp.beta_reduce_n(step_tm, &[vhd, fld_tl, vp, vseq, vd])?;

        // Rewrite `fld_tl next_p next_s vd` back to `wal_scan vh vtl next_p next_s vd`
        let v_ep = mk_fst(cp.arena_mut(), u64_t, p_sb, vv);
        let v_r = mk_snd(cp.arena_mut(), u64_t, p_sb, vv);
        let v_sq = mk_fst(cp.arena_mut(), u64_t, bs, v_r);
        let v_pl = mk_snd(cp.arena_mut(), u64_t, bs, v_r);
        let next_p = cp.arena_mut().mk_app(vh, mk_disk_blk_preimage(cp.arena_mut(), v_ep, v_sq, vp, v_pl));
        let next_s = mk_bv64_add(cp.arena_mut(), vseq, mk_bv64_one(cp.arena_mut()));
        let u_tl = cp.use_lemma(
            wal_scan_unfold,
            ws_u_s,
            vec![],
            vec![(1, ls4k, vtl), (2, d128, next_p), (3, u64_t, next_s)],
        )?;
        let u_tl_s = cp.sym(u_tl)?;

        // Lift u_tl_s through `on_some` lambda
        let fst_c = cp.arena_mut().mk_const(crate::logic::C_FST, vec![lver, disk]);
        let snd_c = cp.arena_mut().mk_const(crate::logic::C_SND, vec![lver, disk]);
        let cons_v = cp.arena_mut().mk_app(cp.arena_mut().mk_const(C_CONS, vec![ver_t]), vv);
        let pair_c = cp.arena_mut().mk_const(C_PAIR, vec![lver, disk]);
        let good_eq = cp.app2_eq(pair_c, cp.app_eq(cons_v, cp.app_eq(fst_c, u_tl_s)?)?, cp.app_eq(snd_c, u_tl_s)?)?;
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![res_ty]);
        let on_seq_bad = mk_pair(cp.arena_mut(), lver, disk, mk_nil(cp.arena_mut(), ver_t), mk_disk_log_fault(cp.arena_mut(), vd, cp.arena_mut().mk_const0(C_EV_WAL_SEQ)));
        let c_eq = cp.app_many_eq(
            cond_c,
            &[cp.refl(cp.arena_mut().mk_eq_typed(u64_t, v_sq, vseq))?, good_eq, cp.refl(on_seq_bad)?],
        )?;
        let lam_eq = cp.abs(10, ver_t, c_eq)?;
        let ver_sec = mk_verify_disk_blk(cp.arena_mut(), vh, vp, mk_sector4k_to_bytes(cp.arena_mut(), vhd));
        let on_torn = mk_pair(cp.arena_mut(), lver, disk, mk_nil(cp.arena_mut(), ver_t), mk_disk_log_fault(cp.arena_mut(), vd, cp.arena_mut().mk_const0(C_EV_WAL_TORN)));
        let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![ver_t, res_ty]);
        let s3 = cp.app_many_eq(oc_c, &[cp.refl(ver_sec)?, cp.refl(on_torn)?, lam_eq])?;
        cp.trans_chain(&[u1, s1, s2, s3])
    })?;

    let wal_recover_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let d128 = ty_digest128(a);
        let disk = ty_posix_disk(a);
        let h_ty = ty_hash_fn(a);
        let vh = a.mk_fvar(0, h_ty);
        let vprev = a.mk_fvar(1, d128);
        let vd = a.mk_fvar(2, disk);
        let vino = a.mk_fvar(3, nat);
        let secs = a.mk_app(mk_disk_durable_inodes(a, vd), vino);
        let body = mk_wal_scan(a, vh, secs, vprev, mk_bv64_zero(a), vd);
        Ok(mk_lam_many(a, &[(0, h_ty), (1, d128), (2, disk), (3, nat)], body))
    };
    let wal_recover_def = admit_def_const_safe(
        core,
        C_WAL_RECOVER,
        0,
        register_posix_disk_sigs,
        wal_recover_rhs,
    )?;
    let wal_recover_unfold = admit_unfold_safe(
        core,
        C_WAL_RECOVER,
        0,
        wal_recover_def,
        |a| vec![ty_hash_fn(a), ty_digest128(a), ty_posix_disk(a), ty_nat(a)],
        register_posix_disk_sigs,
        wal_recover_rhs,
    )?;

    Ok(FramingHashes {
        tag_disk_blk_def,
        magic_wlog_def,
        magic_wlog_len,
        le4_to_bytes_def,
        le4_to_bytes_unfold,
        bytes_to_le4_def,
        bytes_to_le4_unfold,
        le4_bytes_roundtrip,
        le4_bytes_len,
        le8_to_bytes_def,
        le8_to_bytes_unfold,
        bytes_to_le8_def,
        bytes_to_le8_unfold,
        le8_bytes_roundtrip,
        le8_bytes_len,
        disk_blk_body_def,
        disk_blk_body_unfold,
        disk_blk_preimage_def,
        disk_blk_preimage_unfold,
        disk_blk_frame_def,
        disk_blk_frame_unfold,
        encode_disk_blk_def,
        encode_disk_blk_unfold,
        parse_disk_blk_def,
        parse_disk_blk_unfold,
        parse_disk_blk_frame,
        parse_disk_blk_nil,
        verify_disk_blk_def,
        verify_disk_blk_unfold,
        verify_disk_blk_encode,
        verify_disk_blk_corrupt_none,
        ev_missing_def,
        ev_empty_def,
        ev_corrupt_def,
        ev_wal_torn_def,
        ev_wal_seq_def,
        recovery_load_def,
        recovery_load_unfold,
        recovery_load_val_def,
        recovery_load_val_unfold,
        recovery_load_disk_def,
        recovery_load_disk_unfold,
        wal_scan_def,
        wal_scan_unfold,
        wal_scan_nil,
        wal_scan_cons,
        wal_recover_def,
        wal_recover_unfold,
    })
}
