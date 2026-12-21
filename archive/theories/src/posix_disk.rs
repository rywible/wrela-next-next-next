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
use holw_sdk::{mk_c_and, mk_c_imp};

use crate::bv::{
    mk_bv32_of_nat, mk_bv32_rep, mk_bv8_of_nat,
    mk_bv8_zero, mk_le4_to_u32, mk_le8_to_u64, mk_u32_to_le4, mk_u64_to_le8, register_bv_sigs,
    ty_bv32, ty_bv64, ty_bv8, ty_byte4, ty_byte8, BvTheoryHashes, C_BV32_MOD, C_BV64_ADD,
    C_BV64_ONE, C_BV64_ZERO, C_BV8_ONE,
};
use crate::godel_switch::{
    mk_list_len, mk_list_nth, mk_nat_add, mk_nat_le, mk_nat_lt, mk_nat_mul, mk_nat_numeral,
    mk_nat_rec, mk_none, mk_opt_case, mk_some, ty_option, NatArithHashes, C_LIST_LEN, C_NAT_ADD,
    C_OPT_CASE,
};
use crate::logic::{
    mk_app2, mk_app3, mk_app_many, mk_c_cond, mk_c_exists, mk_c_false, mk_c_forall, mk_c_not,
    mk_c_or, mk_fst, mk_lam, mk_lam_many, mk_pair, mk_snd, ty_pair, LogicHashes, Step, TheoryArena,
    TypeBijectionHashes, C_COND, C_PAIR,
};
use crate::nat_list::{
    mk_append, mk_cons, mk_list_fold, mk_nat_suc, mk_nat_zero, mk_nil, ty_list, ty_nat,
    NatListHashes, C_APPEND, C_CONS, C_NAT_SUC,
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
    Ok(cp.deduct(ha2, hb))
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

/// Wrapper around `cp.list_ind` that accepts a beta-reduced inductive step
/// `∀ e t. body[t] ==> body[CONS e t]` and wraps it to `∀ e t. pred t ==> pred (CONS e t)`.
fn cp_list_ind_beta(
    cp: &mut CombProof<'_>,
    nl: &NatListHashes,
    elem_ty: TypeId,
    pred: TermId,
    base: Step,
    step_beta: Step,
) -> Result<Step, CombError> {
    let l = &nl.logic;
    let lc = ty_list(cp.arena_mut(), elem_ty);
    let ve = cp.arena_mut().mk_fvar(901, elem_ty);
    let vt = cp.arena_mut().mk_fvar(902, lc);
    let p_t = cp.arena_mut().mk_app(pred, vt);
    let cons_et = mk_cons(cp.arena_mut(), elem_ty, ve, vt);
    let h_pt = cp.assume(p_t);
    let bt = cp.beta(pred, vt)?;
    let h_bt = cp.eq_mp(bt, h_pt)?;
    let s1 = cp.forall_elim(l, step_beta, ve)?;
    let s2 = cp.forall_elim(l, s1, vt)?;
    let body_cons = cp.mp(l, s2, h_bt)?;
    let bc = cp.beta(pred, cons_et)?;
    let p_cons_th = cp.eq_mp_rev(bc, body_cons)?;
    let imp = cp.disch(l, p_t, p_cons_th)?;
    let step_wrapped = cp.forall_intro_many(l, &[(901, elem_ty), (902, lc)], imp)?;
    cp.list_ind(nl, elem_ty, pred, base, step_wrapped)
}

/// Wrapper around `cp.nat_ind` that accepts a beta-reduced inductive step
/// `∀ n. body[n] ==> body[SUC n]` and wraps it to `∀ n. pred n ==> pred (SUC n)`.
fn cp_nat_ind_beta(
    cp: &mut CombProof<'_>,
    nl: &NatListHashes,
    pred: TermId,
    base: Step,
    step_beta: Step,
) -> Result<Step, CombError> {
    let l = &nl.logic;
    let nat = ty_nat(cp.arena_mut());
    let vn = cp.arena_mut().mk_fvar(901, nat);
    let p_n = cp.arena_mut().mk_app(pred, vn);
    let sn = mk_nat_suc(cp.arena_mut(), vn);
    let h_pn = cp.assume(p_n);
    let bn = cp.beta(pred, vn)?;
    let h_bn = cp.eq_mp(bn, h_pn)?;
    let s1 = cp.forall_elim(l, step_beta, vn)?;
    let body_sn = cp.mp(l, s1, h_bn)?;
    let bsn = cp.beta(pred, sn)?;
    let p_sn_th = cp.eq_mp_rev(bsn, body_sn)?;
    let imp = cp.disch(l, p_n, p_sn_th)?;
    let step_wrapped = cp.forall_intro(l, 901, nat, imp)?;
    cp.nat_ind(nl, pred, base, step_wrapped)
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

        let all = cp_list_ind_beta(cp, nl, tv0, pred, base, step)?;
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
                        let h_px = { let __hb_633 = {
                            let vz = cp.arena_mut().mk_fvar(5, tv0);
                            cp.arena_mut().mk_app(vp, vz)
                        }; cp.subst_thm(5, tv0, __hb_633, he_s, h_ph)? };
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
                        let h_ph = { let __hb_632 = {
                            let vz = cp.arena_mut().mk_fvar(5, tv0);
                            cp.arena_mut().mk_app(vp, vz)
                        }; cp.subst_thm(5, tv0, __hb_632, he, h_px)? };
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

        let all = cp_list_ind_beta(cp, nl, tv0, pred, base, step)?;
        cp.forall_elim(l, all, vxs)
    })?;

    // 3. LIST_HEAD_OPT, LIST_HEAD_OR, LIST_TAIL
    let list_head_opt_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let tv0 = a.ty_var(0);
        let l0 = ty_list(a, tv0);
        let o0 = ty_option(a, tv0);
        let vxs = a.mk_fvar(0, l0);
        let vh = a.mk_fvar(1, tv0);
        let _vacc = a.mk_fvar(2, o0);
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
        let _vacc = cp.arena_mut().mk_fvar(2, o0);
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
        let _vacc = cp.arena_mut().mk_fvar(4, o0);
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
        let _vacc = a.mk_fvar(3, tv0);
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
        let _vacc = cp.arena_mut().mk_fvar(3, tv0);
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
        let _vacc = cp.arena_mut().mk_fvar(5, tv0);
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
            let all = cp_list_ind_beta(cp, nl, tv0, pred, b0, s0)?;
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
        let _vk = a.mk_fvar(2, nat);
        let vacc = a.mk_fvar(3, l0);
        let nil0 = mk_nil(a, tv0);
        let step = { let __hb_631 = mk_cons(a, tv0, vx, vacc); mk_lam_many(a, &[(2, nat), (3, l0)], __hb_631) };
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
        let _vk = cp.arena_mut().mk_fvar(2, nat);
        let vacc = cp.arena_mut().mk_fvar(3, l0);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let step = { let __hb_630 = mk_cons(cp.arena_mut(), tv0, vx, vacc); mk_lam_many(
            cp.arena_mut(),
            &[(2, nat), (3, l0)],__hb_630,
        ) };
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
        let _vk = cp.arena_mut().mk_fvar(2, nat);
        let vacc = cp.arena_mut().mk_fvar(3, l0);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let step = { let __hb_629 = mk_cons(cp.arena_mut(), tv0, vx, vacc); mk_lam_many(
            cp.arena_mut(),
            &[(2, nat), (3, l0)],__hb_629,
        ) };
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
            let ih_tm = { let __hb_628 = mk_list_len(cp.arena_mut(), tv0, rep_k); cp.arena_mut().mk_eq_typed(nat, __hb_628, vk) };
            let ih = cp.assume(ih_tm);
            let rs_s = {
                let sn = mk_nat_suc(cp.arena_mut(), vn);
                let lhs = mk_list_replicate(cp.arena_mut(), tv0, sn, vx);
                let rhs = { let __hb_627 = mk_list_replicate(cp.arena_mut(), tv0, vn, vx); mk_cons(cp.arena_mut(), tv0, vx, __hb_627) };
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
        let all = cp_nat_ind_beta(cp, nl, pred, base, step)?;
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
        let _vk = a.mk_fvar(2, nat);
        let vrec = a.mk_fvar(3, ll);
        let vys = a.mk_fvar(4, l0);
        let vh = a.mk_fvar(5, tv0);
        let nil0 = mk_nil(a, tv0);
        let base_fn = mk_lam(a, 4, l0, nil0);
        let hopt = mk_list_head_opt(a, tv0, vys);
        let tail_y = mk_list_tail(a, tv0, vys);
        let rec_tail = a.mk_app(vrec, tail_y);
        let on_some = { let __hb_626 = mk_cons(a, tv0, vh, rec_tail); mk_lam(a, 5, tv0, __hb_626) };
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
        let _vk = cp.arena_mut().mk_fvar(2, nat);
        let vrec = cp.arena_mut().mk_fvar(3, ll);
        let vys = cp.arena_mut().mk_fvar(4, l0);
        let vh = cp.arena_mut().mk_fvar(5, tv0);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let base_fn = mk_lam(cp.arena_mut(), 4, l0, nil0);
        let hopt = mk_list_head_opt(cp.arena_mut(), tv0, vys);
        let tail_y = mk_list_tail(cp.arena_mut(), tv0, vys);
        let rec_tail = cp.arena_mut().mk_app(vrec, tail_y);
        let on_some = { let __hb_625 = mk_cons(cp.arena_mut(), tv0, vh, rec_tail); mk_lam(cp.arena_mut(), 5, tv0, __hb_625) };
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
        let _vk = cp.arena_mut().mk_fvar(4, nat);
        let vrec = cp.arena_mut().mk_fvar(5, ll);
        let vys = cp.arena_mut().mk_fvar(6, l0);
        let vh = cp.arena_mut().mk_fvar(7, tv0);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let base_fn = mk_lam(cp.arena_mut(), 6, l0, nil0);
        let hopt = mk_list_head_opt(cp.arena_mut(), tv0, vys);
        let tail_y = mk_list_tail(cp.arena_mut(), tv0, vys);
        let rec_tail = cp.arena_mut().mk_app(vrec, tail_y);
        let on_some = { let __hb_624 = mk_cons(cp.arena_mut(), tv0, vh, rec_tail); mk_lam(cp.arena_mut(), 7, tv0, __hb_624) };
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
            let lhs = { let __hb_623 = mk_cons(cp.arena_mut(), tv0, ze, zt); mk_list_head_opt(cp.arena_mut(), tv0, __hb_623) };
            let rhs = mk_some(cp.arena_mut(), tv0, ze);
            cp.arena_mut().mk_eq_typed(o0, lhs, rhs)
        };
        let ho = cp.use_lemma(list_head_opt_cons, ho_s, vec![], vec![(1, tv0, ve), (2, l0, vt)])?;
        let tail_cet = mk_list_tail(cp.arena_mut(), tv0, cet);
        let rec_tail_cet = cp.arena_mut().mk_app(rec_n, tail_cet);
        let on_some_cet = { let __hb_622 = mk_cons(cp.arena_mut(), tv0, vh, rec_tail_cet); mk_lam(
            cp.arena_mut(),
            7,
            tv0,__hb_622,
        ) };
        let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![tv0, l0]);
        let r_nil = cp.refl(nil0)?;
        let r_os = cp.refl(on_some_cet)?;
        let s_ho = cp.app_many_eq(oc_c, &[ho, r_nil, r_os])?;
        let s_ocs = cp_opt_case_some(cp, na, tv0, l0, ve, nil0, on_some_cet)?;
        let s_bos = cp.beta(on_some_cet, ve)?;

        let tc_s = {
            let ze = cp.arena_mut().mk_fvar(1, tv0);
            let zt = cp.arena_mut().mk_fvar(2, l0);
            let lhs = { let __hb_621 = mk_cons(cp.arena_mut(), tv0, ze, zt); mk_list_tail(cp.arena_mut(), tv0, __hb_621) };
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
            let ih_tm = { let __hb_620 = mk_list_take(cp.arena_mut(), tv0, len_t, app_t); cp.arena_mut().mk_eq_typed(l0, __hb_620, vt) };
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
                let rhs = { let __hb_619 = mk_list_take(cp.arena_mut(), tv0, zn, zt); mk_cons(cp.arena_mut(), tv0, ze, __hb_619) };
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
        let all = cp_list_ind_beta(cp, nl, tv0, pred, base, step)?;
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
        let _vk = a.mk_fvar(2, nat);
        let vrec = a.mk_fvar(3, ll);
        let vys = a.mk_fvar(4, l0);
        let base_fn = mk_lam(a, 4, l0, vys);
        let tail_y = mk_list_tail(a, tv0, vys);
        let step_fn = { let __hb_618 = a.mk_app(vrec, tail_y); mk_lam_many(a, &[(2, nat), (3, ll), (4, l0)], __hb_618) };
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
        let _vk = cp.arena_mut().mk_fvar(2, nat);
        let vrec = cp.arena_mut().mk_fvar(3, ll);
        let vys = cp.arena_mut().mk_fvar(4, l0);
        let base_fn = mk_lam(cp.arena_mut(), 4, l0, vys);
        let tail_y = mk_list_tail(cp.arena_mut(), tv0, vys);
        let step_fn = { let __hb_617 = cp.arena_mut().mk_app(vrec, tail_y); mk_lam_many(
            cp.arena_mut(),
            &[(2, nat), (3, ll), (4, l0)],__hb_617,
        ) };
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
        let _vk = cp.arena_mut().mk_fvar(4, nat);
        let vrec = cp.arena_mut().mk_fvar(5, ll);
        let vys = cp.arena_mut().mk_fvar(6, l0);
        let base_fn = mk_lam(cp.arena_mut(), 6, l0, vys);
        let tail_y = mk_list_tail(cp.arena_mut(), tv0, vys);
        let step_fn = { let __hb_616 = cp.arena_mut().mk_app(vrec, tail_y); mk_lam_many(
            cp.arena_mut(),
            &[(4, nat), (5, ll), (6, l0)],__hb_616,
        ) };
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
            let lhs = { let __hb_615 = mk_cons(cp.arena_mut(), tv0, ze, zt); mk_list_tail(cp.arena_mut(), tv0, __hb_615) };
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
            let ih_tm = { let __hb_614 = mk_list_drop(cp.arena_mut(), tv0, len_t, app_t); cp.arena_mut().mk_eq_typed(l0, __hb_614, vys) };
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
        let all = cp_list_ind_beta(cp, nl, tv0, pred, base, step)?;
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
            let ih_tm = { let __hb_612 = mk_append(cp.arena_mut(), tv0, ty, vzs); let __hb_613 = mk_append(cp.arena_mut(), tv0, vt, yz); cp.arena_mut().mk_eq_typed(
                l0,__hb_612,__hb_613,
            ) };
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
        let all = cp_list_ind_beta(cp, nl, tv0, pred, base, step)?;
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
            let ih_tm = { let __hb_611 = mk_append(cp.arena_mut(), tv0, vt, nil0); cp.arena_mut().mk_eq_typed(l0, __hb_611, vt) };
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
        let all = cp_list_ind_beta(cp, nl, tv0, pred, base, step)?;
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
            let lhs = { let __hb_610 = mk_append(cp.arena_mut(), tv0, vxs, vys); mk_list_len(cp.arena_mut(), tv0, __hb_610) };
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
            let ih_tm = { let __hb_608 = mk_list_len(cp.arena_mut(), tv0, app_t); let __hb_609 = mk_nat_add(cp.arena_mut(), lt, ly); cp.arena_mut().mk_eq_typed(
                nat,__hb_608,__hb_609,
            ) };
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
        let all = cp_list_ind_beta(cp, nl, tv0, pred, base, step)?;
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
            let rhs = { let __hb_607 = mk_list_drop(cp.arena_mut(), tv0, vi, vxs); mk_list_head_or(cp.arena_mut(), tv0, vd, __hb_607) };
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
            let lhs = { let __hb_606 = mk_cons(cp.arena_mut(), tv0, ze, zt); mk_list_head_or(cp.arena_mut(), tv0, zd, __hb_606) };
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
            let rhs = { let __hb_605 = mk_list_drop(cp.arena_mut(), tv0, vi, vxs); mk_list_head_or(cp.arena_mut(), tv0, vd, __hb_605) };
            cp.arena_mut().mk_eq_typed(tv0, lhs, rhs)
        };
        let u = cp.use_lemma(list_nth_or_unfold, unf_s, vec![], vec![(1, nat, si), (2, l0, cet)])?;
        let dsc_s = {
            let zn = cp.arena_mut().mk_fvar(0, nat);
            let ze = cp.arena_mut().mk_fvar(2, tv0);
            let zt = cp.arena_mut().mk_fvar(3, l0);
            let sn = mk_nat_suc(cp.arena_mut(), zn);
            let lhs = { let __hb_604 = mk_cons(cp.arena_mut(), tv0, ze, zt); mk_list_drop(cp.arena_mut(), tv0, sn, __hb_604) };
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
        let _vk = a.mk_fvar(4, nat);
        let vrec = a.mk_fvar(5, ll);
        let vys = a.mk_fvar(6, l0);
        let base_fn = { let __hb_603 = { let __hb_207 = mk_list_tail(a, tv0, vys); mk_cons(a, tv0, vv, __hb_207) }; mk_lam(a, 6, l0, __hb_603) };
        let hd = mk_list_head_or(a, tv0, vd, vys);
        let tl = mk_list_tail(a, tv0, vys);
        let step_fn = { let __hb_602 = { let __hb_206 = a.mk_app(vrec, tl); mk_cons(a, tv0, hd, __hb_206) }; mk_lam_many(
            a,
            &[(4, nat), (5, ll), (6, l0)],__hb_602,
        ) };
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
        let _vk = cp.arena_mut().mk_fvar(4, nat);
        let vrec = cp.arena_mut().mk_fvar(5, ll);
        let vys = cp.arena_mut().mk_fvar(6, l0);
        let base_fn = { let __hb_601 = { let __hb_205 = mk_list_tail(cp.arena_mut(), tv0, vys); mk_cons(cp.arena_mut(), tv0, vv, __hb_205) }; mk_lam(
            cp.arena_mut(),
            6,
            l0,__hb_601,
        ) };
        let hd = mk_list_head_or(cp.arena_mut(), tv0, vd, vys);
        let tl = mk_list_tail(cp.arena_mut(), tv0, vys);
        let step_fn = { let __hb_600 = { let __hb_204 = cp.arena_mut().mk_app(vrec, tl); mk_cons(cp.arena_mut(), tv0, hd, __hb_204) }; mk_lam_many(
            cp.arena_mut(),
            &[(4, nat), (5, ll), (6, l0)],__hb_600,
        ) };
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
        let _vk = cp.arena_mut().mk_fvar(4, nat);
        let vrec = cp.arena_mut().mk_fvar(5, ll);
        let vys = cp.arena_mut().mk_fvar(6, l0);
        let base_fn = { let __hb_599 = { let __hb_203 = mk_list_tail(cp.arena_mut(), tv0, vys); mk_cons(cp.arena_mut(), tv0, vv, __hb_203) }; mk_lam(
            cp.arena_mut(),
            6,
            l0,__hb_599,
        ) };
        let hd = mk_list_head_or(cp.arena_mut(), tv0, vd, vys);
        let tl = mk_list_tail(cp.arena_mut(), tv0, vys);
        let step_fn = { let __hb_598 = { let __hb_202 = cp.arena_mut().mk_app(vrec, tl); mk_cons(cp.arena_mut(), tv0, hd, __hb_202) }; mk_lam_many(
            cp.arena_mut(),
            &[(4, nat), (5, ll), (6, l0)],__hb_598,
        ) };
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
            let rhs = { let __hb_597 = mk_list_tail(cp.arena_mut(), tv0, vxs); mk_cons(cp.arena_mut(), tv0, vv, __hb_597) };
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
        let _vk = a.mk_fvar(3, nat);
        let vrec = a.mk_fvar(4, nl_ty);
        let vs2 = a.mk_fvar(5, nat);
        let nil0 = mk_nil(a, tv0);
        let base_fn = mk_lam(a, 5, nat, nil0);
        let f_s2 = a.mk_app(vf, vs2);
        let rec_ss = { let __hb_596 = mk_nat_suc(a, vs2); a.mk_app(vrec, __hb_596) };
        let step_fn = { let __hb_595 = mk_cons(a, tv0, f_s2, rec_ss); mk_lam_many(a, &[(3, nat), (4, nl_ty), (5, nat)], __hb_595) };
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
        let _vk = cp.arena_mut().mk_fvar(3, nat);
        let vrec = cp.arena_mut().mk_fvar(4, nl_ty);
        let vs2 = cp.arena_mut().mk_fvar(5, nat);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let base_fn = mk_lam(cp.arena_mut(), 5, nat, nil0);
        let f_s2 = cp.arena_mut().mk_app(vf, vs2);
        let rec_ss = { let __hb_594 = mk_nat_suc(cp.arena_mut(), vs2); cp.arena_mut().mk_app(vrec, __hb_594) };
        let step_fn = { let __hb_593 = mk_cons(cp.arena_mut(), tv0, f_s2, rec_ss); mk_lam_many(
            cp.arena_mut(),
            &[(3, nat), (4, nl_ty), (5, nat)],__hb_593,
        ) };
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
        let _vk = cp.arena_mut().mk_fvar(3, nat);
        let vrec = cp.arena_mut().mk_fvar(4, nl_ty);
        let vs2 = cp.arena_mut().mk_fvar(5, nat);
        let nil0 = mk_nil(cp.arena_mut(), tv0);
        let base_fn = mk_lam(cp.arena_mut(), 5, nat, nil0);
        let f_s2 = cp.arena_mut().mk_app(vf, vs2);
        let rec_ss = { let __hb_592 = mk_nat_suc(cp.arena_mut(), vs2); cp.arena_mut().mk_app(vrec, __hb_592) };
        let step_fn = { let __hb_591 = mk_cons(cp.arena_mut(), tv0, f_s2, rec_ss); mk_lam_many(
            cp.arena_mut(),
            &[(3, nat), (4, nl_ty), (5, nat)],__hb_591,
        ) };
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
            let lhs = { let __hb_590 = mk_tabulate_from(cp.arena_mut(), tv0, vs, vn, vf); mk_list_len(cp.arena_mut(), tv0, __hb_590) };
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
            let lhs = { let __hb_589 = mk_nat_suc(cp.arena_mut(), zn); mk_tabulate_from(cp.arena_mut(), tv0, zs, __hb_589, zf) };
            let rhs = { let __hb_587 = cp.arena_mut().mk_app(zf, zs); let __hb_588 = { let __hb_201 = mk_nat_suc(cp.arena_mut(), zs); mk_tabulate_from(cp.arena_mut(), tv0, __hb_201, zn, zf) }; mk_cons(
                cp.arena_mut(),
                tv0,__hb_587,__hb_588,
            ) };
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
                let lhs = { let __hb_586 = mk_tabulate_from(cp.arena_mut(), tv0, vs, vk, vf); mk_list_len(cp.arena_mut(), tv0, __hb_586) };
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
        let all = cp_nat_ind_beta(cp, nl, pred, base, step)?;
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
            let eq = { let __hb_584 = a.mk_app(vf, si); let __hb_585 = a.mk_app(vg, si); a.mk_eq_typed(tv0, __hb_584, __hb_585) };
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
            let lhs = { let __hb_583 = mk_nat_suc(cp.arena_mut(), zn); mk_tabulate_from(cp.arena_mut(), tv0, zs, __hb_583, zf) };
            let rhs = { let __hb_581 = cp.arena_mut().mk_app(zf, zs); let __hb_582 = { let __hb_200 = mk_nat_suc(cp.arena_mut(), zs); mk_tabulate_from(cp.arena_mut(), tv0, __hb_200, zn, zf) }; mk_cons(
                cp.arena_mut(),
                tv0,__hb_581,__hb_582,
            ) };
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
            let f_s_eq_f_sz = { let __hb_580 = cp.app_eq(vf, az_r)?; cp.sym(__hb_580)? };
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
                let sum_eq_tm = { let __hb_579 = mk_nat_add(cp.arena_mut(), si, vd); cp.arena_mut().mk_eq_typed(nat, __hb_579, vk) };
                let ssi = mk_nat_suc(cp.arena_mut(), si);
                let le_ssi_sk = {
                    let hd = cp.assume(sum_eq_tm);
                    let asl = cp.nat_add_suc_l(na, si, vd);
                    let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
                    let s_hd = cp.app_eq(suc_c, hd)?;
                    let sum2 = cp.trans(asl, s_hd)?;
                    let le2 = cp.nat_le_from_add(na, ssi, sk, vd, sum2)?;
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
        let all = cp_nat_ind_beta(cp, nl, pred, base, step)?;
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
            let lhs = { let __hb_578 = mk_nat_add(cp.arena_mut(), vn, vm); mk_tabulate_from(cp.arena_mut(), tv0, vs, __hb_578, vf) };
            let t1 = mk_tabulate_from(cp.arena_mut(), tv0, vs, vn, vf);
            let t2 = { let __hb_577 = mk_nat_add(cp.arena_mut(), vs, vn); mk_tabulate_from(cp.arena_mut(), tv0, __hb_577, vm, vf) };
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
            let lhs = { let __hb_576 = mk_nat_suc(cp.arena_mut(), zn); mk_tabulate_from(cp.arena_mut(), tv0, zs, __hb_576, zf) };
            let rhs = { let __hb_574 = cp.arena_mut().mk_app(zf, zs); let __hb_575 = { let __hb_199 = mk_nat_suc(cp.arena_mut(), zs); mk_tabulate_from(cp.arena_mut(), tv0, __hb_199, zn, zf) }; mk_cons(
                cp.arena_mut(),
                tv0,__hb_574,__hb_575,
            ) };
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
                let lhs = { let __hb_573 = mk_nat_add(cp.arena_mut(), vk, vm); mk_tabulate_from(cp.arena_mut(), tv0, vs, __hb_573, vf) };
                let t1 = mk_tabulate_from(cp.arena_mut(), tv0, vs, vk, vf);
                let t2 = { let __hb_572 = mk_nat_add(cp.arena_mut(), vs, vk); mk_tabulate_from(cp.arena_mut(), tv0, __hb_572, vm, vf) };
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
            let l4 = { let __hb_571 = cp.app2_eq(app_c, r_t1, t2_eq)?; cp.app_eq(cons_fs, __hb_571)? };

            let t2_end = { let __hb_570 = { let __hb_198 = mk_nat_suc(cp.arena_mut(), vk); mk_nat_add(cp.arena_mut(), vs, __hb_198) }; mk_tabulate_from(cp.arena_mut(), tv0, __hb_570, vm, vf) };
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
        let all = cp_nat_ind_beta(cp, nl, pred, base, step)?;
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
            { let __hb_569 = mk_list_nth_or(a, tv0, vd, vi, xs_tm); mk_lam(a, 4, nat, __hb_569) }
        };
        let pbody = {
            let f_xs = mk_fn(cp.arena_mut(), vxs);
            let lhs = { let __hb_568 = mk_list_len(cp.arena_mut(), tv0, vxs); mk_tabulate_from(cp.arena_mut(), tv0, nz, __hb_568, f_xs) };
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
            let lhs = { let __hb_567 = mk_nat_suc(cp.arena_mut(), zn); mk_tabulate_from(cp.arena_mut(), tv0, zs, __hb_567, zf) };
            let rhs = { let __hb_565 = cp.arena_mut().mk_app(zf, zs); let __hb_566 = { let __hb_197 = mk_nat_suc(cp.arena_mut(), zs); mk_tabulate_from(cp.arena_mut(), tv0, __hb_197, zn, zf) }; mk_cons(
                cp.arena_mut(),
                tv0,__hb_565,__hb_566,
            ) };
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
            let ih_tm = { let __hb_564 = mk_tabulate_from(cp.arena_mut(), tv0, nz, len_t, f_t); cp.arena_mut().mk_eq_typed(
                l0,__hb_564,
                vt,
            ) };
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
                let lhs = { let __hb_563 = mk_cons(cp.arena_mut(), tv0, ze, zt); mk_list_nth_or(cp.arena_mut(), tv0, zd, nz, __hb_563) };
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
                    let lhs = { let __hb_562 = mk_nat_suc(cp.arena_mut(), vs); mk_tabulate_from(cp.arena_mut(), tv0, __hb_562, vk, f_cht) };
                    let rhs = mk_tabulate_from(cp.arena_mut(), tv0, vs, vk, f_t);
                    { let __hb_561 = cp.arena_mut().mk_eq_typed(l0, lhs, rhs); mk_c_forall(cp.arena_mut(), 6, nat, __hb_561) }
                };
                let pred_sh = mk_lam(cp.arena_mut(), 5, nat, p_sh);
                let b_sh = {
                    let ss = mk_nat_suc(cp.arena_mut(), vs);
                    let t1 = cp.use_lemma(tabulate_from_zero, tz_s, vec![], vec![(0, nat, ss), (2, nf, f_cht)])?;
                    let t2 = cp.use_lemma(tabulate_from_zero, tz_s, vec![], vec![(0, nat, vs), (2, nf, f_t)])?;
                    let t2_s = cp.sym(t2)?;
                    { let __hb_560 = cp.trans(t1, t2_s)?; cp.forall_intro(l, 6, nat, __hb_560)? }
                };
                let s_sh = {
                    let vm = cp.arena_mut().mk_fvar(7, nat);
                    let ih2_tm = {
                        let lhs = { let __hb_559 = mk_nat_suc(cp.arena_mut(), vs); mk_tabulate_from(cp.arena_mut(), tv0, __hb_559, vm, f_cht) };
                        let rhs = mk_tabulate_from(cp.arena_mut(), tv0, vs, vm, f_t);
                        { let __hb_558 = cp.arena_mut().mk_eq_typed(l0, lhs, rhs); mk_c_forall(cp.arena_mut(), 6, nat, __hb_558) }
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
                        let lhs = { let __hb_556 = mk_nat_suc(cp.arena_mut(), zi); let __hb_557 = mk_cons(cp.arena_mut(), tv0, ze, zt); mk_list_nth_or(cp.arena_mut(), tv0, zd, __hb_556, __hb_557) };
                        let rhs = mk_list_nth_or(cp.arena_mut(), tv0, zd, zi, zt);
                        cp.arena_mut().mk_eq_typed(tv0, lhs, rhs)
                    };
                    let nsc = cp.use_lemma(
                        list_nth_or_suc_cons,
                        ns_s,
                        vec![],
                        vec![(0, tv0, vd), (1, nat, vs), (3, tv0, vh), (4, l0, vt)],
                    )?;
                    let b2 = { let __hb_555 = cp.beta(f_t, vs)?; cp.sym(__hb_555)? };
                    let hd_e = cp.trans_chain(&[b1, nsc, b2])?;
                    let cons_c = cp.arena_mut().mk_const(C_CONS, vec![tv0]);
                    let mid = cp.app2_eq(cons_c, hd_e, ih2_ss)?;
                    let eq = cp.trans_chain(&[t1, mid, t2_s])?;
                    let body = cp.forall_intro(l, 6, nat, eq)?;
                    let imp = cp.disch(l, ih2_tm, body)?;
                    cp.forall_intro(l, 7, nat, imp)?
                };
                let all_sh = cp_nat_ind_beta(cp, nl, pred_sh, b_sh, s_sh)?;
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
        let all = cp_list_ind_beta(cp, nl, tv0, pred, base, step)?;
        cp.forall_elim(l, all, vxs)
    })?;

    // 9. SUBSET_REORDER xs ys := ∀w. LIST_MEM w xs ==> LIST_MEM w ys
    let subset_reorder_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let tv0 = a.ty_var(0);
        let l0 = ty_list(a, tv0);
        let vxs = a.mk_fvar(0, l0);
        let vys = a.mk_fvar(1, l0);
        let vw = a.mk_fvar(2, tv0);
        let imp = { let __hb_553 = mk_list_mem(a, tv0, vw, vxs); let __hb_554 = mk_list_mem(a, tv0, vw, vys); mk_c_imp(a, __hb_553, __hb_554) };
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
            let l0 = { let __hb_552 = a.ty_var(0); ty_list(a, __hb_552) };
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
                let lhs = { let __hb_551 = mk_list_replicate(cp.arena_mut(), tv0, zn, zx); mk_list_len(
                    cp.arena_mut(),
                    tv0,__hb_551,
                ) };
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
                let lhs = { let __hb_550 = cp.arena_mut().mk_const0(C_IS_DIGEST128_REP); cp.arena_mut().mk_app(__hb_550, vbs) };
                let rhs = { let __hb_549 = mk_list_len(cp.arena_mut(), u8_t, vbs); cp.arena_mut().mk_eq_typed(nat, __hb_549, n128) };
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
        let rp_s = { let __hb_548 = cp.arena_mut().mk_const0(C_IS_DIGEST128_REP); cp.arena_mut().mk_app(__hb_548, rd) };
        let rp = cp.ref_thm(digest128_bij.rep_prop, rp_s);
        let is_unf_s = {
            let vbs = cp.arena_mut().mk_fvar(0, bs);
            let lhs = { let __hb_547 = cp.arena_mut().mk_const0(C_IS_DIGEST128_REP); cp.arena_mut().mk_app(__hb_547, vbs) };
            let rhs = { let __hb_546 = mk_list_len(cp.arena_mut(), u8_t, vbs); cp.arena_mut().mk_eq_typed(nat, __hb_546, n128) };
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
            Ok({ let __hb_545 = mk_list_replicate(a, u8_t, n128, z8); mk_abs_digest128(a, __hb_545) })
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
        let heq = { let __hb_543 = a.mk_app(vh, vx); let __hb_544 = a.mk_app(vh, vy); a.mk_eq_typed(d128, __hb_543, __hb_544) };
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
        |a| vec![ty_hash_fn(a), { let __hb_542 = ty_bytes(a); ty_list(a, __hb_542) }],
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
        let heq = { let __hb_540 = cp.arena_mut().mk_app(vh, vx); let __hb_541 = cp.arena_mut().mk_app(vh, vy); cp.arena_mut().mk_eq_typed(d128, __hb_540, __hb_541) };

        let unf_s = {
            let zx = cp.arena_mut().mk_fvar(4, bs);
            let zy = cp.arena_mut().mk_fvar(5, bs);
            let zmx = mk_list_mem(cp.arena_mut(), bs, zx, vs);
            let zmy = mk_list_mem(cp.arena_mut(), bs, zy, vs);
            let zheq = { let __hb_538 = cp.arena_mut().mk_app(vh, zx); let __hb_539 = cp.arena_mut().mk_app(vh, zy); cp.arena_mut().mk_eq_typed(d128, __hb_538, __hb_539) };
            let zhyp = { let __hb_537 = mk_c_and(cp.arena_mut(), zmy, zheq); mk_c_and(cp.arena_mut(), zmx, __hb_537) };
            let zxeq = cp.arena_mut().mk_eq_typed(bs, zx, zy);
            let zimp = mk_c_imp(cp.arena_mut(), zhyp, zxeq);
            let rhs = { let __hb_536 = mk_c_forall(cp.arena_mut(), 5, bs, zimp); mk_c_forall(cp.arena_mut(), 4, bs, __hb_536) };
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
            Ok({ let __hb_535 = a.mk_abs(nat, z8); mk_sector512(a, __hb_535) })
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
        let body = { let __hb_534 = { let __hb_196 = mk_c_cond(a, u8_t, lt, b_new, b_old); mk_lam(a, 3, nat, __hb_196) }; mk_sector512(a, __hb_534) };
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
        let f = { let __hb_533 = a.mk_const0(C_SEC512_BYTE); a.mk_app(__hb_533, vs) };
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
        let f = { let __hb_532 = mk_list_nth_or(a, u8_t, z8, vi, vbs); mk_lam(a, 1, nat, __hb_532) };
        Ok({ let __hb_531 = mk_sector512(a, f); mk_lam(a, 0, bs, __hb_531) })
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

        let k_eq_tm = { let __hb_530 = mk_nat_add(cp.arena_mut(), len_bs, vk); cp.arena_mut().mk_eq_typed(nat, __hb_530, n512) };
        let h_k = cp.assume(k_eq_tm);
        let h_k_sym = cp.sym(h_k)?; // 512 = len_bs + k

        let s_enc = mk_bytes_to_sector512(cp.arena_mut(), vbs);
        let lhs = mk_sector512_to_bytes(cp.arena_mut(), s_enc);
        let f_bs = { let __hb_529 = mk_list_nth_or(cp.arena_mut(), u8_t, z8, vi, vbs); mk_lam(cp.arena_mut(), 3, nat, __hb_529) };

        // Unfold sector512_to_bytes, bytes_to_sector512, and proj_mk
        let u1_s = {
            let zs = cp.arena_mut().mk_fvar(0, s512);
            let fz = { let __hb_528 = cp.arena_mut().mk_const0(C_SEC512_BYTE); cp.arena_mut().mk_app(__hb_528, zs) };
            { let __hb_526 = mk_sector512_to_bytes(cp.arena_mut(), zs); let __hb_527 = mk_tabulate_from(cp.arena_mut(), u8_t, nz, n512, fz); cp.arena_mut().mk_eq_typed(
                bs,__hb_526,__hb_527,
            ) }
        };
        let u1 = cp.use_lemma(sector512_to_bytes_unfold, u1_s, vec![], vec![(0, s512, s_enc)])?;
        let u2_s = {
            let zbs = cp.arena_mut().mk_fvar(0, bs);
            let zf = { let __hb_525 = mk_list_nth_or(cp.arena_mut(), u8_t, z8, vi, zbs); mk_lam(cp.arena_mut(), 3, nat, __hb_525) };
            { let __hb_193 = { let __hb_524 = cp.arena_mut(); bs_to_s512_ty(__hb_524) }; let __hb_194 = mk_bytes_to_sector512(cp.arena_mut(), zbs); let __hb_195 = mk_sector512(cp.arena_mut(), zf); cp.arena_mut().mk_eq_typed(__hb_193, __hb_194, __hb_195) }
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
            let t_lhs = { let __hb_523 = mk_nat_add(cp.arena_mut(), zn, zm); mk_tabulate_from(cp.arena_mut(), tv0, zs, __hb_523, zf) };
            let t_rhs = { let __hb_521 = mk_tabulate_from(cp.arena_mut(), tv0, zs, zn, zf); let __hb_522 = { let __hb_192 = mk_nat_add(cp.arena_mut(), zs, zn); mk_tabulate_from(cp.arena_mut(), tv0, __hb_192, zm, zf) }; mk_append(
                cp.arena_mut(),
                tv0,__hb_521,__hb_522,
            ) };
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
            let zf = { let __hb_520 = mk_list_nth_or(cp.arena_mut(), tv0, zd, zi, zxs); mk_lam(cp.arena_mut(), 4, nat, __hb_520) };
            let t_lhs = { let __hb_519 = mk_list_len(cp.arena_mut(), tv0, zxs); mk_tabulate_from(cp.arena_mut(), tv0, nz, __hb_519, zf) };
            cp.arena_mut().mk_eq_typed(l0, t_lhs, zxs)
        };
        let s4_l = cp.use_lemma(
            lc.tabulate_list_nth_or,
            tln_s,
            vec![(0, u8_t)],
            vec![(0, u8_t, z8), (1, bs, vbs)],
        )?;
        let pad_tm = { let __hb_518 = mk_nat_add(cp.arena_mut(), nz, len_bs); mk_tabulate_from(
            cp.arena_mut(),
            u8_t,__hb_518,
            vk,
            f_bs,
        ) };
        let app_c = cp.arena_mut().mk_const(C_APPEND, vec![u8_t]);
        let r_pad = cp.refl(pad_tm)?;
        let s4 = cp.app2_eq(app_c, s4_l, r_pad)?;
        let full_eq = cp.trans_chain(&[u1, s2, s3, s4])?;

        let ex_pred = { let __hb_517 = { let __hb_191 = mk_append(cp.arena_mut(), u8_t, vbs, vpad); cp.arena_mut().mk_eq_typed(bs, lhs, __hb_191) }; mk_lam(
            cp.arena_mut(),
            1,
            bs,__hb_517,
        ) };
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
            Ok({ let __hb_516 = a.mk_abs(nat, z512); mk_sector4k(a, __hb_516) })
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
        let cond_tear = { let __hb_515 = mk_c_and(a, c2, c3); mk_c_and(a, c1, __hb_515) };
        let sub_o = mk_sec4k_sub(a, vo, vk);
        let sub_n = mk_sec4k_sub(a, vn, vk);
        let torn = mk_tear_sector512(a, sub_o, sub_n, vc);
        let whole = { let __hb_514 = a.mk_app(vm, vk); mk_c_cond(a, s512, __hb_514, sub_n, sub_o) };
        let inner = mk_c_cond(a, s512, cond_tear, torn, whole);
        let body = { let __hb_513 = mk_lam(a, 5, nat, inner); mk_sector4k(a, __hb_513) };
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
        Ok({ let __hb_512 = mk_c_not(a, eq); mk_lam_many(a, &[(0, s4k), (1, s4k)], __hb_512) })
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
            { let __hb_511 = mk_sec4k_sub(a, vs, nk); mk_sector512_to_bytes(a, __hb_511) }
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
        Ok({ let __hb_510 = { let __hb_190 = mk_lam(a, 1, nat, sub); mk_sector4k(a, __hb_190) }; mk_lam(a, 0, bs, __hb_510) })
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
            let h = { let __hb_509 = mk_list_len(cp.arena_mut(), u8_t, zbs); mk_nat_le(cp.arena_mut(), __hb_509, n512) };
            let lhs = { let __hb_508 = mk_bytes_to_sector512(cp.arena_mut(), zbs); mk_sector512_to_bytes(cp.arena_mut(), __hb_508) };
            let eq = { let __hb_507 = mk_append(cp.arena_mut(), u8_t, zbs, zp); cp.arena_mut().mk_eq_typed(bs, lhs, __hb_507) };
            { let __hb_506 = mk_c_exists(cp.arena_mut(), 1, bs, eq); mk_c_imp(cp.arena_mut(), h, __hb_506) }
        };
        let r512 = cp.ref_thm(sector512_roundtrip_prefix, r512_s);
        let ex_p512 = cp.mp(l, r512, h_le)?;

        let s_enc = mk_bytes_to_sector4k(cp.arena_mut(), vbs);
        let lhs = mk_sector4k_to_bytes(cp.arena_mut(), s_enc);

        // Unfold sector4k_to_bytes s_enc = APPEND (s512_to_bs (sub s_enc 0)) rest7
        let rest7 = {
            let chunk = |a: &mut HolArena, k: u128| {
                let nk = mk_nat_numeral(a, k);
                { let __hb_505 = mk_sec4k_sub(a, s_enc, nk); mk_sector512_to_bytes(a, __hb_505) }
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
                { let __hb_504 = mk_sec4k_sub(a, zs, nk); mk_sector512_to_bytes(a, __hb_504) }
            };
            let mut cur = chunk(cp.arena_mut(), 7);
            for k in (0..7).rev() {
                let c = chunk(cp.arena_mut(), k);
                cur = mk_append(cp.arena_mut(), u8_t, c, cur);
            }
            { let __hb_503 = mk_sector4k_to_bytes(cp.arena_mut(), zs); cp.arena_mut().mk_eq_typed(bs, __hb_503, cur) }
        };
        let u1 = cp.use_lemma(sector4k_to_bytes_unfold, u1_s, vec![], vec![(0, s4k, s_enc)])?;

        // Show sub s_enc 0 = bytes_to_sector512 vbs
        let f_s4k = { let __hb_502 = { let __hb_189 = { let __hb_46 = mk_nat_mul(cp.arena_mut(), vk, n512); mk_list_drop(cp.arena_mut(), u8_t, __hb_46, vbs) }; mk_bytes_to_sector512(
                cp.arena_mut(),__hb_189,
            ) }; mk_lam(
            cp.arena_mut(),
            2,
            nat,__hb_502,
        ) };
        let u2_s = {
            let zbs = cp.arena_mut().mk_fvar(0, bs);
            let zf = { let __hb_501 = { let __hb_188 = { let __hb_45 = mk_nat_mul(cp.arena_mut(), vk, n512); mk_list_drop(cp.arena_mut(), u8_t, __hb_45, zbs) }; mk_bytes_to_sector512(
                    cp.arena_mut(),__hb_188,
                ) }; mk_lam(
                cp.arena_mut(),
                2,
                nat,__hb_501,
            ) };
            { let __hb_499 = mk_bytes_to_sector4k(cp.arena_mut(), zbs); let __hb_500 = mk_sector4k(cp.arena_mut(), zf); cp.arena_mut().mk_eq_typed(s4k, __hb_499, __hb_500) }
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
            { let __hb_498 = mk_list_drop(cp.arena_mut(), tv0, nz, zxs); cp.arena_mut().mk_eq_typed(l0, __hb_498, zxs) }
        };
        let dz = cp.use_lemma(lc.list_drop_zero, dz_s, vec![(0, u8_t)], vec![(1, bs, vbs)])?;
        let d_eq = cp.trans(p4, dz)?;
        let b2s_c = cp.arena_mut().mk_const0(C_BYTES_TO_SECTOR512);
        let p5 = cp.app_eq(b2s_c, d_eq)?;
        let sub0_eq = cp.trans_chain(&[p1, p2, p3, p5])?; // sub s_enc 0 = bytes_to_sector512 vbs

        let s512_c = cp.arena_mut().mk_const0(C_SECTOR512_TO_BYTES);
        let c0_eq = cp.app_eq(s512_c, sub0_eq)?;

        let p512_eq_tm = { let __hb_496 = { let __hb_187 = mk_bytes_to_sector512(cp.arena_mut(), vbs); mk_sector512_to_bytes(cp.arena_mut(), __hb_187) }; let __hb_497 = mk_append(cp.arena_mut(), u8_t, vbs, vpad); cp.arena_mut().mk_eq_typed(
            bs,__hb_496,__hb_497,
        ) };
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
            let a1 = { let __hb_495 = mk_append(cp.arena_mut(), tv0, zx, zy); mk_append(cp.arena_mut(), tv0, __hb_495, zz) };
            let a2 = { let __hb_494 = mk_append(cp.arena_mut(), tv0, zy, zz); mk_append(cp.arena_mut(), tv0, zx, __hb_494) };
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
        let ex_pred = { let __hb_493 = { let __hb_186 = mk_append(cp.arena_mut(), u8_t, vbs, vq); cp.arena_mut().mk_eq_typed(bs, lhs, __hb_186) }; mk_lam(
            cp.arena_mut(),
            5,
            bs,__hb_493,
        ) };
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
        let p0 = { let __hb_492 = ty_pair(a, nat, u32_t); mk_pair(a, nat, __hb_492, vi, p1) };
        let inl = mk_inl(a, fp, nat, p0);
        let body = { let __hb_491 = a.mk_const0(C_MK_FD_TARGET); a.mk_app(__hb_491, inl) };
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
        let body = { let __hb_490 = a.mk_const0(C_MK_FD_TARGET); a.mk_app(__hb_490, inr) };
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
        let on_l = { let __hb_489 = mk_app3(a, vff, ino, pos, flg); mk_lam(a, 3, fp, __hb_489) };
        let sum_val = { let __hb_488 = a.mk_const0(C_FD_TARGET_SUM); a.mk_app(__hb_488, vt) };
        let body = mk_sum_case(a, fp, nat, tv0, sum_val, on_l, vfd);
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
        let p0 = { let __hb_487 = ty_pair(cp.arena_mut(), nat, u32_t); mk_pair(cp.arena_mut(), nat, __hb_487, vi, p1) };
        let inl_p = mk_inl(cp.arena_mut(), fp, nat, p0);
        let inr_d = mk_inr(cp.arena_mut(), fp, nat, vd);

        let uf_s = { let __hb_486 = { let __hb_185 = cp.arena_mut().mk_const0(C_MK_FD_TARGET); cp.arena_mut().mk_app(__hb_185, inl_p) }; cp.arena_mut().mk_eq_typed(
            fdt,
            ff,__hb_486,
        ) };
        let uf = cp.ref_thm(fd_file_unfold, uf_s);
        let ud_s = {
            let zd = cp.arena_mut().mk_fvar(0, nat);
            let zinr = mk_inr(cp.arena_mut(), fp, nat, zd);
            { let __hb_484 = mk_fd_dir(cp.arena_mut(), zd); let __hb_485 = { let __hb_184 = cp.arena_mut().mk_const0(C_MK_FD_TARGET); cp.arena_mut().mk_app(__hb_184, zinr) }; cp.arena_mut().mk_eq_typed(
                fdt,__hb_484,__hb_485,
            ) }
        };
        let ud = cp.use_lemma(fd_dir_unfold, ud_s, vec![], vec![(0, nat, vd)])?;

        let pf = { let __hb_482 = cp.app_eq(sum_c, uf)?; let __hb_483 = cp_rec_proj_mk(cp, &fd_target_rec, 0, C_MK_FD_TARGET, C_FD_TARGET_SUM, &[fdt_rep], &[inl_p])?; cp.trans(__hb_482,__hb_483,
        )? };
        let pd = { let __hb_480 = cp.app_eq(sum_c, ud)?; let __hb_481 = cp_rec_proj_mk(cp, &fd_target_rec, 0, C_MK_FD_TARGET, C_FD_TARGET_SUM, &[fdt_rep], &[inr_d])?; cp.trans(__hb_480,__hb_481,
        )? };
        let pf_s = cp.sym(pf)?;
        let inl_eq_inr = cp.trans_chain(&[pf_s, s1, pd])?;

        let neq_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let tv1 = cp.arena_mut().ty_var(1);
            let sm = ty_sum(cp.arena_mut(), tv0, tv1);
            let zx = cp.arena_mut().mk_fvar(0, tv0);
            let zy = cp.arena_mut().mk_fvar(1, tv1);
            let eq = { let __hb_478 = mk_inl(cp.arena_mut(), tv0, tv1, zx); let __hb_479 = mk_inr(cp.arena_mut(), tv0, tv1, zy); cp.arena_mut().mk_eq_typed(sm, __hb_478, __hb_479) };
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
            let lying_ty = { let __hb_477 = ty_option(a, s4k); ty_fun_many(a, &[nat, nat], __hb_477) };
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
        let lc = { let __hb_476 = mk_sched_lying_corrupt(a, vs); mk_app2(a, __hb_476, vi, vk) };
        let eq = { let __hb_475 = mk_none(a, s4k); a.mk_eq_typed(os4k, lc, __hb_475) };
        let body = { let __hb_474 = mk_c_forall(a, 2, nat, eq); mk_c_forall(a, 1, nat, __hb_474) };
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
        let updated = { let __hb_473 = mk_sector4k_zero(a); mk_list_set_at(a, s4k, __hb_473, w_sec, w_val, mj) };
        let eq = a.mk_eq_typed(nat, vj, w_ino);
        let body = { let __hb_472 = mk_c_cond(a, ls4k, eq, updated, mj); mk_lam(a, 2, nat, __hb_472) };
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
        let mask = { let __hb_471 = mk_sched_sub_mask(a, vs); mk_app2(a, __hb_471, w_ino, w_sec) };
        let tidx = { let __hb_470 = mk_sched_tear_idx(a, vs); mk_app2(a, __hb_470, w_ino, w_sec) };
        let cut = { let __hb_469 = mk_sched_byte_cut(a, vs); mk_app2(a, __hb_469, w_ino, w_sec) };
        let torn = mk_tear_sector4k(a, old_sec, w_val, mask, tidx, cut);
        let updated = mk_list_set_at(a, s4k, z4k, w_sec, torn, mj);
        let eq = a.mk_eq_typed(nat, vj, w_ino);
        let body = { let __hb_468 = mk_c_cond(a, ls4k, eq, updated, mj); mk_lam(a, 3, nat, __hb_468) };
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
        let step = { let __hb_467 = { let __hb_183 = mk_inode_map_set(a, vm0, vw); a.mk_app(vrec, __hb_183) }; mk_lam_many(
            a,
            &[(2, dw), (3, mm), (4, imap)],__hb_467,
        ) };
        let fld = mk_list_fold(a, dw, mm, base, step, vws);
        Ok({ let __hb_466 = a.mk_app(fld, vm); mk_lam_many(a, &[(0, imap), (1, dwl)], __hb_466) })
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
        |a| vec![ty_inode_map(a), { let __hb_465 = ty_dirty_write(a); ty_list(a, __hb_465) }],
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
        let step = { let __hb_464 = { let __hb_182 = mk_inode_map_set(cp.arena_mut(), vm0, vw); cp.arena_mut().mk_app(vrec, __hb_182) }; mk_lam_many(
            cp.arena_mut(),
            &[(2, dw), (3, mm), (4, imap)],__hb_464,
        ) };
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
        let step = { let __hb_463 = { let __hb_181 = mk_inode_map_set(cp.arena_mut(), vm0, vw); cp.arena_mut().mk_app(vrec, __hb_181) }; mk_lam_many(
            cp.arena_mut(),
            &[(4, dw), (5, mm), (6, imap)],__hb_463,
        ) };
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
            let neq = { let __hb_462 = { let __hb_180 = mk_fst(a, nat, p_ns, vw); a.mk_eq_typed(nat, __hb_180, vj) }; mk_c_not(a, __hb_462) };
            { let __hb_461 = mk_c_imp(a, mem, neq); mk_c_forall(a, 3, dw, __hb_461) }
        };
        let pbody = {
            let hyp = mk_hyp(cp.arena_mut(), vws);
            let lhs = { let __hb_179 = { let __hb_460 = cp.arena_mut(); mk_apply_write_list(__hb_460, vm, vws) }; cp.arena_mut().mk_app(__hb_179, vj) };
            let rhs = cp.arena_mut().mk_app(vm, vj);
            let eq = cp.arena_mut().mk_eq_typed(ls4k, lhs, rhs);
            { let __hb_459 = mk_c_imp(cp.arena_mut(), hyp, eq); mk_c_forall(cp.arena_mut(), 1, imap, __hb_459) }
        };
        let pred = mk_lam(cp.arena_mut(), 0, dwl, pbody);

        let base = {
            let nil_dw = mk_nil(cp.arena_mut(), dw);
            let hyp = mk_hyp(cp.arena_mut(), nil_dw);
            let aw_n_s = {
                let zm = cp.arena_mut().mk_fvar(0, imap);
                { let __hb_458 = mk_apply_write_list(cp.arena_mut(), zm, nil_dw); cp.arena_mut().mk_eq_typed(imap, __hb_458, zm) }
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
                let lhs = { let __hb_178 = { let __hb_457 = cp.arena_mut(); mk_apply_write_list(__hb_457, vm, vt) }; cp.arena_mut().mk_app(__hb_178, vj) };
                let rhs = cp.arena_mut().mk_app(vm, vj);
                let eq = cp.arena_mut().mk_eq_typed(ls4k, lhs, rhs);
                { let __hb_456 = mk_c_imp(cp.arena_mut(), hyp, eq); mk_c_forall(cp.arena_mut(), 1, imap, __hb_456) }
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
                { let __hb_455 = mk_cons(cp.arena_mut(), tv0, zx, zt); mk_list_mem(cp.arena_mut(), tv0, zx, __hb_455) }
            };
            let mh = cp.use_lemma(
                lc.list_mem_here,
                mem_here_s,
                vec![(0, dw)],
                vec![(0, dw, vh), (3, dwl, vt)],
            )?;
            let h_vh = cp.forall_elim(l, hc, vh)?;
            let neq_hj = cp.mp(l, h_vh, mh)?; // ¬(FST vh = vj)
            let neq_jh = { let __hb_454 = mk_fst(cp.arena_mut(), nat, p_ns, vh); cp_neq_sym(cp, l, nat, __hb_454, vj, neq_hj)? };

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
                    { let __hb_452 = mk_list_mem(cp.arena_mut(), tv0, zx, zt); let __hb_453 = { let __hb_177 = mk_cons(cp.arena_mut(), tv0, ze, zt); mk_list_mem(cp.arena_mut(), tv0, zx, __hb_177) }; mk_c_imp(
                        cp.arena_mut(),__hb_452,__hb_453,
                    ) }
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
                let lhs = { let __hb_451 = mk_cons(cp.arena_mut(), dw, ze, zt); mk_apply_write_list(cp.arena_mut(), zm, __hb_451) };
                let rhs = { let __hb_450 = mk_inode_map_set(cp.arena_mut(), zm, ze); mk_apply_write_list(cp.arena_mut(), __hb_450, zt) };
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
                let upd = { let __hb_449 = mk_sector4k_zero(cp.arena_mut()); mk_list_set_at(cp.arena_mut(), s4k, __hb_449, w_sec, w_val, mj) };
                let eq = cp.arena_mut().mk_eq_typed(nat, zj, w_ino);
                let rhs = { let __hb_448 = mk_c_cond(cp.arena_mut(), ls4k, eq, upd, mj); mk_lam(cp.arena_mut(), 2, nat, __hb_448) };
                { let __hb_447 = mk_inode_map_set(cp.arena_mut(), zm, zw); cp.arena_mut().mk_eq_typed(imap, __hb_447, rhs) }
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
            let upd = { let __hb_446 = mk_sector4k_zero(cp.arena_mut()); mk_list_set_at(cp.arena_mut(), s4k, __hb_446, h_sec, h_val, mj) };
            let s4 = cp_cond_of_false(cp, l, ls4k, neq_jh, upd, mj)?;
            let eq = cp.trans_chain(&[s1, eq_tail, s2, s3, s4])?;
            let imp1 = cp.disch(l, hyp_c, eq)?;
            let all_m = cp.forall_intro(l, 1, imap, imp1)?;
            let imp = cp.disch(l, ih_tm, all_m)?;
            cp.forall_intro_many(l, &[(4, dw), (5, dwl)], imp)?
        };
        let all = cp_list_ind_beta(cp, nl, dw, pred, base, step)?;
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
        let step = { let __hb_445 = { let __hb_176 = mk_inode_map_tear(a, vs, vm0, vw); a.mk_app(vrec, __hb_176) }; mk_lam_many(
            a,
            &[(3, dw), (4, mm), (5, imap)],__hb_445,
        ) };
        let fld = mk_list_fold(a, dw, mm, base, step, vws);
        Ok({ let __hb_444 = a.mk_app(fld, vm); mk_lam_many(a, &[(0, sc), (1, imap), (2, dwl)], __hb_444) })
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
        |a| vec![ty_crash_sched(a), ty_inode_map(a), { let __hb_443 = ty_dirty_write(a); ty_list(a, __hb_443) }],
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
        let step = { let __hb_442 = { let __hb_175 = mk_inode_map_tear(cp.arena_mut(), vs, vm0, vw); cp.arena_mut().mk_app(vrec, __hb_175) }; mk_lam_many(
            cp.arena_mut(),
            &[(3, dw), (4, mm), (5, imap)],__hb_442,
        ) };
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
        let step = { let __hb_441 = { let __hb_174 = mk_inode_map_tear(cp.arena_mut(), vs, vm0, vw); cp.arena_mut().mk_app(vrec, __hb_174) }; mk_lam_many(
            cp.arena_mut(),
            &[(5, dw), (6, mm), (7, imap)],__hb_441,
        ) };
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
                let neq = { let __hb_440 = { let __hb_173 = mk_fst(a, nat, p_ns, vw); a.mk_eq_typed(nat, __hb_173, vj) }; mk_c_not(a, __hb_440) };
                { let __hb_439 = mk_c_imp(a, mem, neq); mk_c_forall(a, 4, dw, __hb_439) }
            };
            let pbody = {
                let hyp = mk_hyp(cp.arena_mut(), vws);
                let lhs = { let __hb_172 = { let __hb_438 = cp.arena_mut(); mk_apply_crash_writes(__hb_438, vs, vm, vws) }; cp.arena_mut().mk_app(__hb_172, vj) };
                let rhs = cp.arena_mut().mk_app(vm, vj);
                let eq = cp.arena_mut().mk_eq_typed(ls4k, lhs, rhs);
                { let __hb_437 = mk_c_imp(cp.arena_mut(), hyp, eq); mk_c_forall(cp.arena_mut(), 2, imap, __hb_437) }
            };
            let pred = mk_lam(cp.arena_mut(), 0, dwl, pbody);

            let base = {
                let nil_dw = mk_nil(cp.arena_mut(), dw);
                let hyp = mk_hyp(cp.arena_mut(), nil_dw);
                let acn_s = {
                    let zs = cp.arena_mut().mk_fvar(0, sc);
                    let zm = cp.arena_mut().mk_fvar(1, imap);
                    { let __hb_436 = mk_apply_crash_writes(cp.arena_mut(), zs, zm, nil_dw); cp.arena_mut().mk_eq_typed(imap, __hb_436, zm) }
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
                    let lhs = { let __hb_171 = { let __hb_435 = cp.arena_mut(); mk_apply_crash_writes(__hb_435, vs, vm, vt) }; cp.arena_mut().mk_app(__hb_171, vj) };
                    let rhs = cp.arena_mut().mk_app(vm, vj);
                    let eq = cp.arena_mut().mk_eq_typed(ls4k, lhs, rhs);
                    { let __hb_434 = mk_c_imp(cp.arena_mut(), hyp, eq); mk_c_forall(cp.arena_mut(), 2, imap, __hb_434) }
                };
                let ih = cp.assume(ih_tm);
                let hyp_c = mk_hyp(cp.arena_mut(), cht);
                let hc = cp.assume(hyp_c);

                let mem_here_s = {
                    let tv0 = cp.arena_mut().ty_var(0);
                    let l0 = ty_list(cp.arena_mut(), tv0);
                    let zx = cp.arena_mut().mk_fvar(0, tv0);
                    let zt = cp.arena_mut().mk_fvar(3, l0);
                    { let __hb_433 = mk_cons(cp.arena_mut(), tv0, zx, zt); mk_list_mem(cp.arena_mut(), tv0, zx, __hb_433) }
                };
                let mh = cp.use_lemma(
                    lc.list_mem_here,
                    mem_here_s,
                    vec![(0, dw)],
                    vec![(0, dw, vh), (3, dwl, vt)],
                )?;
                let h_vh = cp.forall_elim(l, hc, vh)?;
                let neq_hj = cp.mp(l, h_vh, mh)?;
                let neq_jh = { let __hb_432 = mk_fst(cp.arena_mut(), nat, p_ns, vh); cp_neq_sym(cp, l, nat, __hb_432, vj, neq_hj)? };

                let hyp_t = {
                    let mt = mk_list_mem(cp.arena_mut(), dw, vw, vt);
                    let h_mt = cp.assume(mt);
                    let mem_there_s = {
                        let tv0 = cp.arena_mut().ty_var(0);
                        let l0 = ty_list(cp.arena_mut(), tv0);
                        let zx = cp.arena_mut().mk_fvar(0, tv0);
                        let ze = cp.arena_mut().mk_fvar(2, tv0);
                        let zt = cp.arena_mut().mk_fvar(3, l0);
                        { let __hb_430 = mk_list_mem(cp.arena_mut(), tv0, zx, zt); let __hb_431 = { let __hb_170 = mk_cons(cp.arena_mut(), tv0, ze, zt); mk_list_mem(cp.arena_mut(), tv0, zx, __hb_170) }; mk_c_imp(
                            cp.arena_mut(),__hb_430,__hb_431,
                        ) }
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
                    let lhs = { let __hb_429 = mk_cons(cp.arena_mut(), dw, ze, zt); mk_apply_crash_writes(cp.arena_mut(), zs, zm, __hb_429) };
                    let rhs = { let __hb_428 = mk_inode_map_tear(cp.arena_mut(), zs, zm, ze); mk_apply_crash_writes(cp.arena_mut(), zs, __hb_428, zt) };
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
                    let mask = { let __hb_427 = mk_sched_sub_mask(cp.arena_mut(), zs); mk_app2(cp.arena_mut(), __hb_427, w_ino, w_sec) };
                    let tidx = { let __hb_426 = mk_sched_tear_idx(cp.arena_mut(), zs); mk_app2(cp.arena_mut(), __hb_426, w_ino, w_sec) };
                    let cut = { let __hb_425 = mk_sched_byte_cut(cp.arena_mut(), zs); mk_app2(cp.arena_mut(), __hb_425, w_ino, w_sec) };
                    let torn = mk_tear_sector4k(cp.arena_mut(), old_sec, w_val, mask, tidx, cut);
                    let upd = mk_list_set_at(cp.arena_mut(), s4k, z4k, w_sec, torn, mj);
                    let eq = cp.arena_mut().mk_eq_typed(nat, zj, w_ino);
                    let rhs = { let __hb_424 = mk_c_cond(cp.arena_mut(), ls4k, eq, upd, mj); mk_lam(cp.arena_mut(), 3, nat, __hb_424) };
                    { let __hb_423 = mk_inode_map_tear(cp.arena_mut(), zs, zm, zw); cp.arena_mut().mk_eq_typed(imap, __hb_423, rhs) }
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
            let all = cp_list_ind_beta(cp, nl, dw, pred, base, step)?;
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
        let lc_k = { let __hb_422 = mk_sched_lying_corrupt(a, vs); mk_app2(a, __hb_422, vino, vk) };
        let all_none = { let __hb_421 = { let __hb_169 = mk_none(a, s4k); a.mk_eq_typed(os4k, lc_k, __hb_169) }; mk_c_forall(a, 3, nat, __hb_421) };
        let m_ino = a.mk_app(vm, vino);
        let nz = mk_nat_zero(a);
        let len_m = mk_list_len(a, s4k, m_ino);
        let orig_k = { let __hb_420 = mk_sector4k_zero(a); mk_list_nth_or(a, s4k, __hb_420, vk, m_ino) };
        let on_some = mk_lam(a, 4, s4k, vbad);
        let cell_fn = { let __hb_419 = mk_opt_case(a, s4k, s4k, lc_k, orig_k, on_some); mk_lam(a, 3, nat, __hb_419) };
        let corrupted = mk_tabulate_from(a, s4k, nz, len_m, cell_fn);
        let body = { let __hb_418 = mk_c_cond(a, ls4k, all_none, m_ino, corrupted); mk_lam(a, 2, nat, __hb_418) };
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
            let lc = { let __hb_417 = mk_sched_lying_corrupt(cp.arena_mut(), vs); mk_app2(cp.arena_mut(), __hb_417, zi, zk) };
            let eq = { let __hb_416 = mk_none(cp.arena_mut(), s4k); cp.arena_mut().mk_eq_typed(os4k, lc, __hb_416) };
            let rhs = { let __hb_415 = mk_c_forall(cp.arena_mut(), 2, nat, eq); mk_c_forall(cp.arena_mut(), 1, nat, __hb_415) };
            cp.arena_mut().mk_eq_typed(b, h_tm, rhs)
        };
        let hu = cp.ref_thm(ct.honest_drive_unfold, hu_s);
        let all_ik = cp.eq_mp(hu, h_honest)?;
        let all_k = cp.forall_elim(l, all_ik, vino)?;

        let alc_s = {
            let lc_k = { let __hb_414 = mk_sched_lying_corrupt(cp.arena_mut(), vs); mk_app2(cp.arena_mut(), __hb_414, vino, vk) };
            let all_none = { let __hb_413 = { let __hb_168 = mk_none(cp.arena_mut(), s4k); cp.arena_mut().mk_eq_typed(os4k, lc_k, __hb_168) }; mk_c_forall(cp.arena_mut(), 3, nat, __hb_413) };
            let m_ino = cp.arena_mut().mk_app(vm, vino);
            let nz = mk_nat_zero(cp.arena_mut());
            let len_m = mk_list_len(cp.arena_mut(), s4k, m_ino);
            let orig_k = { let __hb_412 = mk_sector4k_zero(cp.arena_mut()); mk_list_nth_or(cp.arena_mut(), s4k, __hb_412, vk, m_ino) };
            let on_some = mk_lam(cp.arena_mut(), 4, s4k, vbad);
            let cell_fn = { let __hb_411 = mk_opt_case(cp.arena_mut(), s4k, s4k, lc_k, orig_k, on_some); mk_lam(cp.arena_mut(), 3, nat, __hb_411) };
            let corrupted = mk_tabulate_from(cp.arena_mut(), s4k, nz, len_m, cell_fn);
            let rhs = { let __hb_410 = mk_c_cond(cp.arena_mut(), ls4k, all_none, m_ino, corrupted); mk_lam(cp.arena_mut(), 2, nat, __hb_410) };
            { let __hb_409 = mk_apply_lying_corrupt(cp.arena_mut(), vs, vm); cp.arena_mut().mk_eq_typed(imap, __hb_409, rhs) }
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
        let f_tm = mk_apply_lying_corrupt(cp.arena_mut(), vs, vm);
        let fn_eq = cp.fun_ext_from_pointwise(nat, ls4k, 2, f_tm, vm, pt_eq)?;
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
        let upd_dm = { let __hb_408 = { let __hb_166 = a.mk_eq_typed(dk, vk, e_key); let __hb_167 = a.mk_app(vdm0, vk); mk_c_cond(a, opt_ino, __hb_166, e_val, __hb_167) }; mk_lam(
            a,
            5,
            dk,__hb_408,
        ) };
        let step = { let __hb_407 = a.mk_app(vrec, upd_dm); mk_lam_many(a, &[(2, dd), (3, dmdm), (4, dmap)], __hb_407) };
        let fld = mk_list_fold(a, dd, dmdm, base, step, vds);
        Ok({ let __hb_406 = a.mk_app(fld, vdm); mk_lam_many(a, &[(0, dmap), (1, ddl)], __hb_406) })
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
        |a| vec![ty_dir_map(a), { let __hb_405 = ty_dirty_dir(a); ty_list(a, __hb_405) }],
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
        let upd_dm = { let __hb_404 = { let __hb_164 = cp.arena_mut().mk_eq_typed(dk, vk, e_key); let __hb_165 = cp.arena_mut().mk_app(vdm0, vk); mk_c_cond(
                cp.arena_mut(),
                opt_ino,__hb_164,
                e_val,__hb_165,
            ) }; mk_lam(
            cp.arena_mut(),
            5,
            dk,__hb_404,
        ) };
        let step = { let __hb_403 = cp.arena_mut().mk_app(vrec, upd_dm); mk_lam_many(
            cp.arena_mut(),
            &[(2, dd), (3, dmdm), (4, dmap)],__hb_403,
        ) };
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
        let upd_dm = { let __hb_402 = { let __hb_162 = cp.arena_mut().mk_eq_typed(dk, vk, e_key); let __hb_163 = cp.arena_mut().mk_app(vdm0, vk); mk_c_cond(
                cp.arena_mut(),
                opt_ino,__hb_162,
                e_val,__hb_163,
            ) }; mk_lam(
            cp.arena_mut(),
            7,
            dk,__hb_402,
        ) };
        let step = { let __hb_401 = cp.arena_mut().mk_app(vrec, upd_dm); mk_lam_many(
            cp.arena_mut(),
            &[(4, dd), (5, dmdm), (6, dmap)],__hb_401,
        ) };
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
                let n = { let __hb_400 = mk_snd(a, nat, p_bo, e); mk_fst(a, bs, opt_ino, __hb_400) };
                mk_pair(a, nat, bs, d, n)
            };
            let mk_hyp = |a: &mut HolArena, xs: TermId| -> TermId {
                let mem = mk_list_mem(a, dd, ve, xs);
                let neq = { let __hb_399 = { let __hb_161 = mk_ekey(a, ve); a.mk_eq_typed(dk, __hb_161, vk) }; mk_c_not(a, __hb_399) };
                { let __hb_398 = mk_c_imp(a, mem, neq); mk_c_forall(a, 3, dd, __hb_398) }
            };
            let pbody = {
                let hyp = mk_hyp(cp.arena_mut(), vds);
                let lhs = { let __hb_160 = { let __hb_397 = cp.arena_mut(); mk_apply_dir_list(__hb_397, vdm, vds) }; cp.arena_mut().mk_app(__hb_160, vk) };
                let rhs = cp.arena_mut().mk_app(vdm, vk);
                let eq = cp.arena_mut().mk_eq_typed(opt_ino, lhs, rhs);
                { let __hb_396 = mk_c_imp(cp.arena_mut(), hyp, eq); mk_c_forall(cp.arena_mut(), 1, dmap, __hb_396) }
            };
            let pred = mk_lam(cp.arena_mut(), 0, ddl, pbody);

            let base = {
                let nil_dd = mk_nil(cp.arena_mut(), dd);
                let hyp = mk_hyp(cp.arena_mut(), nil_dd);
                let adn_s = {
                    let zdm = cp.arena_mut().mk_fvar(0, dmap);
                    { let __hb_395 = mk_apply_dir_list(cp.arena_mut(), zdm, nil_dd); cp.arena_mut().mk_eq_typed(dmap, __hb_395, zdm) }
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
                    let lhs = { let __hb_159 = { let __hb_394 = cp.arena_mut(); mk_apply_dir_list(__hb_394, vdm, vt) }; cp.arena_mut().mk_app(__hb_159, vk) };
                    let rhs = cp.arena_mut().mk_app(vdm, vk);
                    let eq = cp.arena_mut().mk_eq_typed(opt_ino, lhs, rhs);
                    { let __hb_393 = mk_c_imp(cp.arena_mut(), hyp, eq); mk_c_forall(cp.arena_mut(), 1, dmap, __hb_393) }
                };
                let ih = cp.assume(ih_tm);
                let hyp_c = mk_hyp(cp.arena_mut(), cht);
                let hc = cp.assume(hyp_c);

                let mem_here_s = {
                    let tv0 = cp.arena_mut().ty_var(0);
                    let l0 = ty_list(cp.arena_mut(), tv0);
                    let zx = cp.arena_mut().mk_fvar(0, tv0);
                    let zt = cp.arena_mut().mk_fvar(3, l0);
                    { let __hb_392 = mk_cons(cp.arena_mut(), tv0, zx, zt); mk_list_mem(cp.arena_mut(), tv0, zx, __hb_392) }
                };
                let mh = cp.use_lemma(
                    lc.list_mem_here,
                    mem_here_s,
                    vec![(0, dd)],
                    vec![(0, dd, vh), (3, ddl, vt)],
                )?;
                let h_vh = cp.forall_elim(l, hc, vh)?;
                let neq_hk = cp.mp(l, h_vh, mh)?;
                let neq_kh = { let __hb_391 = mk_ekey(cp.arena_mut(), vh); cp_neq_sym(cp, l, dk, __hb_391, vk, neq_hk)? };

                let hyp_t = {
                    let mt = mk_list_mem(cp.arena_mut(), dd, ve, vt);
                    let h_mt = cp.assume(mt);
                    let mem_there_s = {
                        let tv0 = cp.arena_mut().ty_var(0);
                        let l0 = ty_list(cp.arena_mut(), tv0);
                        let zx = cp.arena_mut().mk_fvar(0, tv0);
                        let ze = cp.arena_mut().mk_fvar(2, tv0);
                        let zt = cp.arena_mut().mk_fvar(3, l0);
                        { let __hb_389 = mk_list_mem(cp.arena_mut(), tv0, zx, zt); let __hb_390 = { let __hb_158 = mk_cons(cp.arena_mut(), tv0, ze, zt); mk_list_mem(cp.arena_mut(), tv0, zx, __hb_158) }; mk_c_imp(
                            cp.arena_mut(),__hb_389,__hb_390,
                        ) }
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
                    let h_val = { let __hb_388 = mk_snd(cp.arena_mut(), nat, p_bo, zh); mk_snd(cp.arena_mut(), bs, opt_ino, __hb_388) };
                    let upd = { let __hb_387 = { let __hb_156 = cp.arena_mut().mk_eq_typed(dk, zk, h_key); let __hb_157 = cp.arena_mut().mk_app(zdm, zk); mk_c_cond(
                            cp.arena_mut(),
                            opt_ino,__hb_156,
                            h_val,__hb_157,
                        ) }; mk_lam(
                        cp.arena_mut(),
                        7,
                        dk,__hb_387,
                    ) };
                    let lhs = { let __hb_386 = mk_cons(cp.arena_mut(), dd, zh, zt); mk_apply_dir_list(cp.arena_mut(), zdm, __hb_386) };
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
            let all = cp_list_ind_beta(cp, nl, dd, pred, base, step)?;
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
                let n = { let __hb_385 = mk_snd(a, nat, p_bo, e); mk_fst(a, bs, opt_ino, __hb_385) };
                mk_pair(a, nat, bs, d, n)
            };
            let mk_eval = |a: &mut HolArena, e: TermId| -> TermId {
                { let __hb_384 = mk_snd(a, nat, p_bo, e); mk_snd(a, bs, opt_ino, __hb_384) }
            };
            let mk_hyp = |a: &mut HolArena, xs: TermId| -> TermId {
                let mem = mk_list_mem(a, dd, ve, xs);
                let eq_k = { let __hb_383 = mk_ekey(a, ve); a.mk_eq_typed(dk, __hb_383, vk) };
                let eq_v = { let __hb_382 = mk_eval(a, ve); a.mk_eq_typed(opt_ino, __hb_382, vnew) };
                { let __hb_381 = { let __hb_155 = mk_c_imp(a, eq_k, eq_v); mk_c_imp(a, mem, __hb_155) }; mk_c_forall(a, 4, dd, __hb_381) }
            };
            let mk_goal = |a: &mut HolArena, dm: TermId, xs: TermId| -> TermId {
                let dm_applied = mk_apply_dir_list(a, dm, xs);
                let lhs = a.mk_app(dm_applied, vk);
                let e1 = { let __hb_379 = a.mk_app(dm, vk); a.mk_eq_typed(opt_ino, lhs, __hb_379) };
                let e2 = a.mk_eq_typed(opt_ino, lhs, vnew);
                mk_c_or(a, e1, e2)
            };
            let pbody = {
                let hyp = mk_hyp(cp.arena_mut(), vds);
                let g = mk_goal(cp.arena_mut(), vdm, vds);
                { let __hb_378 = mk_c_imp(cp.arena_mut(), hyp, g); mk_c_forall(cp.arena_mut(), 1, dmap, __hb_378) }
            };
            let pred = mk_lam(cp.arena_mut(), 0, ddl, pbody);

            let base = {
                let nil_dd = mk_nil(cp.arena_mut(), dd);
                let hyp = mk_hyp(cp.arena_mut(), nil_dd);
                let adn_s = {
                    let zdm = cp.arena_mut().mk_fvar(0, dmap);
                    { let __hb_377 = mk_apply_dir_list(cp.arena_mut(), zdm, nil_dd); cp.arena_mut().mk_eq_typed(dmap, __hb_377, zdm) }
                };
                let an = cp.use_lemma(apply_dir_list_nil, adn_s, vec![], vec![(0, dmap, vdm)])?;
                let rk = cp.refl(vk)?;
                let eq = cp.mk_comb(an, rk)?;
                let lhs = { let __hb_154 = { let __hb_376 = cp.arena_mut(); mk_apply_dir_list(__hb_376, vdm, nil_dd) }; cp.arena_mut().mk_app(__hb_154, vk) };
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
                    { let __hb_375 = mk_c_imp(cp.arena_mut(), hyp, g); mk_c_forall(cp.arena_mut(), 1, dmap, __hb_375) }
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
                    let upd = { let __hb_374 = { let __hb_152 = cp.arena_mut().mk_eq_typed(dk, zk, h_key); let __hb_153 = cp.arena_mut().mk_app(zdm, zk); mk_c_cond(
                            cp.arena_mut(),
                            opt_ino,__hb_152,
                            h_val,__hb_153,
                        ) }; mk_lam(
                        cp.arena_mut(),
                        7,
                        dk,__hb_374,
                    ) };
                    let lhs = { let __hb_373 = mk_cons(cp.arena_mut(), dd, zh, zt); mk_apply_dir_list(cp.arena_mut(), zdm, __hb_373) };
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
                        { let __hb_371 = mk_list_mem(cp.arena_mut(), tv0, zx, zt); let __hb_372 = { let __hb_151 = mk_cons(cp.arena_mut(), tv0, ze, zt); mk_list_mem(cp.arena_mut(), tv0, zx, __hb_151) }; mk_c_imp(
                            cp.arena_mut(),__hb_371,__hb_372,
                        ) }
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

                let lhs_c = { let __hb_150 = { let __hb_370 = cp.arena_mut(); mk_apply_dir_list(__hb_370, vdm, cht) }; cp.arena_mut().mk_app(__hb_150, vk) };
                let dm_k = cp.arena_mut().mk_app(vdm, vk);
                let g_e1 = cp.arena_mut().mk_eq_typed(opt_ino, lhs_c, dm_k);
                let g_e2 = cp.arena_mut().mk_eq_typed(opt_ino, lhs_c, vnew);

                let lhs_n = { let __hb_149 = { let __hb_369 = cp.arena_mut(); mk_apply_dir_list(__hb_369, upd_vh, vt) }; cp.arena_mut().mk_app(__hb_149, vk) };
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
                            { let __hb_368 = mk_cons(cp.arena_mut(), tv0, zx, zt); mk_list_mem(cp.arena_mut(), tv0, zx, __hb_368) }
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
            let all = cp_list_ind_beta(cp, nl, dd, pred, base, step)?;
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
        let entry = { let __hb_367 = mk_pair(a, nat, s4k, vsec, vval); mk_pair(a, nat, p_ns, vino, __hb_367) };
        let inodes_new = { let __hb_366 = mk_disk_inodes(a, vd); mk_inode_map_set(a, __hb_366, entry) };
        let single = { let __hb_365 = mk_nil(a, dw); mk_cons(a, dw, entry, __hb_365) };
        let dw_new = { let __hb_364 = mk_disk_dirty_writes(a, vd); mk_append(a, dw, __hb_364, single) };
        let body = { let __hb_358 = mk_disk_durable_inodes(a, vd); let __hb_359 = mk_disk_dir_entries(a, vd); let __hb_360 = mk_disk_durable_dir(a, vd); let __hb_361 = mk_disk_dirty_dirs(a, vd); let __hb_362 = mk_disk_open_fds(a, vd); let __hb_363 = mk_disk_fault_log(a, vd); mk_posix_disk(
            a,
            inodes_new,__hb_358,
            dw_new,__hb_359,__hb_360,__hb_361,__hb_362,__hb_363,
        ) };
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
        let is_ino = { let __hb_357 = { let __hb_148 = mk_fst(a, nat, p_ns, vw); a.mk_eq_typed(nat, __hb_148, vino) }; mk_lam(a, 2, dw, __hb_357) };
        let not_ino = { let __hb_356 = { let __hb_147 = { let __hb_44 = mk_fst(a, nat, p_ns, vw); a.mk_eq_typed(nat, __hb_44, vino) }; mk_c_not(a, __hb_147) }; mk_lam(a, 2, dw, __hb_356) };
        let dw_cur = mk_disk_dirty_writes(a, vd);
        let to_commit = mk_list_filter(a, dw, is_ino, dw_cur);
        let remaining = mk_list_filter(a, dw, not_ino, dw_cur);
        let dur_new = { let __hb_355 = mk_disk_durable_inodes(a, vd); mk_apply_write_list(a, __hb_355, to_commit) };
        let body = { let __hb_349 = mk_disk_inodes(a, vd); let __hb_350 = mk_disk_dir_entries(a, vd); let __hb_351 = mk_disk_durable_dir(a, vd); let __hb_352 = mk_disk_dirty_dirs(a, vd); let __hb_353 = mk_disk_open_fds(a, vd); let __hb_354 = mk_disk_fault_log(a, vd); mk_posix_disk(
            a,__hb_349,
            dur_new,
            remaining,__hb_350,__hb_351,__hb_352,__hb_353,__hb_354,
        ) };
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
        let fds_new = { let __hb_348 = { let __hb_144 = a.mk_eq_typed(u32_t, vf2, vfd); let __hb_145 = mk_none(a, fdt); let fds_vd = mk_disk_open_fds(a, vd); let __hb_146 = a.mk_app(fds_vd, vf2); mk_c_cond(
                a,
                ofdt,__hb_144,__hb_145,__hb_146,
            ) }; mk_lam(
            a,
            2,
            u32_t,__hb_348,
        ) };
        let body = { let __hb_341 = mk_disk_inodes(a, vd); let __hb_342 = mk_disk_durable_inodes(a, vd); let __hb_343 = mk_disk_dirty_writes(a, vd); let __hb_344 = mk_disk_dir_entries(a, vd); let __hb_345 = mk_disk_durable_dir(a, vd); let __hb_346 = mk_disk_dirty_dirs(a, vd); let __hb_347 = mk_disk_fault_log(a, vd); mk_posix_disk(
            a,__hb_341,__hb_342,__hb_343,__hb_344,__hb_345,__hb_346,
            fds_new,__hb_347,
        ) };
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
        let de_new = { let __hb_340 = { let __hb_142 = a.mk_eq_typed(dk, vk, nk); let __hb_143 = { let __hb_40 = a.mk_eq_typed(dk, vk, ok); let __hb_41 = mk_none(a, nat); let __hb_42 = a.mk_app(de, vk); mk_c_cond(
                    a,
                    opt_ino,__hb_40,__hb_41,__hb_42,
                ) }; mk_c_cond(
                a,
                opt_ino,__hb_142,
                src,__hb_143,
            ) }; mk_lam(
            a,
            5,
            dk,__hb_340,
        ) };
        let e_new = { let __hb_339 = mk_pair(a, bs, opt_ino, vnn, src); mk_pair(a, nat, p_bo, vnd, __hb_339) };
        let e_old = { let __hb_338 = { let __hb_141 = mk_none(a, nat); mk_pair(a, bs, opt_ino, von, __hb_141) }; mk_pair(a, nat, p_bo, vod, __hb_338) };
        let two = { let __hb_337 = { let __hb_140 = mk_nil(a, dd); mk_cons(a, dd, e_old, __hb_140) }; mk_cons(a, dd, e_new, __hb_337) };
        let dd_new = { let __hb_336 = mk_disk_dirty_dirs(a, vd); mk_append(a, dd, __hb_336, two) };
        let body = { let __hb_330 = mk_disk_inodes(a, vd); let __hb_331 = mk_disk_durable_inodes(a, vd); let __hb_332 = mk_disk_dirty_writes(a, vd); let __hb_333 = mk_disk_durable_dir(a, vd); let __hb_334 = mk_disk_open_fds(a, vd); let __hb_335 = mk_disk_fault_log(a, vd); mk_posix_disk(
            a,__hb_330,__hb_331,__hb_332,
            de_new,__hb_333,
            dd_new,__hb_334,__hb_335,
        ) };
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
        let is_dir = { let __hb_329 = { let __hb_139 = mk_fst(a, nat, p_bo, ve); a.mk_eq_typed(nat, __hb_139, vdir) }; mk_lam(a, 2, dd, __hb_329) };
        let not_dir = { let __hb_328 = { let __hb_138 = { let __hb_39 = mk_fst(a, nat, p_bo, ve); a.mk_eq_typed(nat, __hb_39, vdir) }; mk_c_not(a, __hb_138) }; mk_lam(a, 2, dd, __hb_328) };
        let dd_cur = mk_disk_dirty_dirs(a, vd);
        let to_commit = mk_list_filter(a, dd, is_dir, dd_cur);
        let remaining = mk_list_filter(a, dd, not_dir, dd_cur);
        let dur_new = { let __hb_327 = mk_disk_durable_dir(a, vd); mk_apply_dir_list(a, __hb_327, to_commit) };
        let body = { let __hb_321 = mk_disk_inodes(a, vd); let __hb_322 = mk_disk_durable_inodes(a, vd); let __hb_323 = mk_disk_dirty_writes(a, vd); let __hb_324 = mk_disk_dir_entries(a, vd); let __hb_325 = mk_disk_open_fds(a, vd); let __hb_326 = mk_disk_fault_log(a, vd); mk_posix_disk(
            a,__hb_321,__hb_322,__hb_323,__hb_324,
            dur_new,
            remaining,__hb_325,__hb_326,
        ) };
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
        let fl_new = { let __hb_320 = mk_disk_fault_log(a, vd); mk_cons(a, fe, vev, __hb_320) };
        let body = { let __hb_313 = mk_disk_inodes(a, vd); let __hb_314 = mk_disk_durable_inodes(a, vd); let __hb_315 = mk_disk_dirty_writes(a, vd); let __hb_316 = mk_disk_dir_entries(a, vd); let __hb_317 = mk_disk_durable_dir(a, vd); let __hb_318 = mk_disk_dirty_dirs(a, vd); let __hb_319 = mk_disk_open_fds(a, vd); mk_posix_disk(
            a,__hb_313,__hb_314,__hb_315,__hb_316,__hb_317,__hb_318,__hb_319,
            fl_new,
        ) };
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
        let sub = { let __hb_312 = mk_disk_dirty_writes(a, vd); mk_subset_reorder(a, dw, vws, __hb_312) };
        let not_in = { let __hb_311 = { let __hb_137 = mk_list_mem(a, dw, vw, vws); mk_c_not(a, __hb_137) }; mk_lam(a, 3, dw, __hb_311) };
        let rem = { let __hb_310 = mk_disk_dirty_writes(a, vd); mk_list_filter(a, dw, not_in, __hb_310) };
        let dur_new = { let __hb_309 = mk_disk_durable_inodes(a, vd); mk_apply_write_list(a, __hb_309, vws) };
        let d_next = { let __hb_303 = mk_disk_inodes(a, vd); let __hb_304 = mk_disk_dir_entries(a, vd); let __hb_305 = mk_disk_durable_dir(a, vd); let __hb_306 = mk_disk_dirty_dirs(a, vd); let __hb_307 = mk_disk_open_fds(a, vd); let __hb_308 = mk_disk_fault_log(a, vd); mk_posix_disk(
            a,__hb_303,
            dur_new,
            rem,__hb_304,__hb_305,__hb_306,__hb_307,__hb_308,
        ) };
        let eq = a.mk_eq_typed(disk, vd2, d_next);
        let body = { let __hb_302 = mk_c_and(a, sub, eq); mk_c_exists(a, 2, dwl, __hb_302) };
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
        let in_dw = { let __hb_301 = { let __hb_136 = mk_disk_dirty_writes(a, vd); mk_list_mem(a, dw, vw, __hb_136) }; mk_lam(a, 2, dw, __hb_301) };
        let f_writes = { let __hb_300 = mk_sched_writes(a, vs); mk_list_filter(a, dw, in_dw, __hb_300) };
        let dur_inodes_1 = { let __hb_299 = mk_disk_durable_inodes(a, vd); mk_apply_crash_writes(a, vs, __hb_299, f_writes) };
        let dur_inodes_2 = mk_apply_lying_corrupt(a, vs, dur_inodes_1);
        let in_dd = { let __hb_298 = { let __hb_135 = mk_disk_dirty_dirs(a, vd); mk_list_mem(a, dd, ve, __hb_135) }; mk_lam(a, 3, dd, __hb_298) };
        let d_dirs = { let __hb_297 = mk_sched_dirs(a, vs); mk_list_filter(a, dd, in_dd, __hb_297) };
        let dur_dir_1 = { let __hb_296 = mk_disk_durable_dir(a, vd); mk_apply_dir_list(a, __hb_296, d_dirs) };
        let empty_fds = { let __hb_295 = mk_none(a, fdt); a.mk_abs(u32_t, __hb_295) };
        let body = { let __hb_292 = mk_nil(a, dw); let __hb_293 = mk_nil(a, dd); let __hb_294 = mk_disk_fault_log(a, vd); mk_posix_disk(
            a,
            dur_inodes_2,
            dur_inodes_2,__hb_292,
            dur_dir_1,
            dur_dir_1,__hb_293,
            empty_fds,__hb_294,
        ) };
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
            let eq = { let __hb_291 = mk_disk_write_sector(a, vd, vi, vs, vv); a.mk_eq_typed(disk, vd2, __hb_291) };
            let ex = { let __hb_290 = { let __hb_134 = mk_c_exists(a, 5, s4k, eq); mk_c_exists(a, 4, nat, __hb_134) }; mk_c_exists(a, 3, nat, __hb_290) };
            { let __hb_289 = { let __hb_133 = a.mk_const0(C_OP_FS_WRITE); a.mk_eq_typed(optag, vop, __hb_133) }; mk_c_and(a, __hb_289, ex) }
        };
        let c_sp = { let __hb_287 = { let __hb_132 = a.mk_const0(C_OP_SPONT_FLUSH); a.mk_eq_typed(optag, vop, __hb_132) }; let __hb_288 = mk_spontaneous_flush_rel(a, vd, vd2); mk_c_and(
            a,__hb_287,__hb_288,
        ) };
        let c_ff = {
            let vi = a.mk_fvar(3, nat);
            let eq = { let __hb_286 = mk_disk_fsync_file(a, vd, vi); a.mk_eq_typed(disk, vd2, __hb_286) };
            { let __hb_284 = { let __hb_131 = a.mk_const0(C_OP_FS_FSYNC_FILE); a.mk_eq_typed(optag, vop, __hb_131) }; let __hb_285 = mk_c_exists(a, 3, nat, eq); mk_c_and(
                a,__hb_284,__hb_285,
            ) }
        };
        let c_cl = {
            let vf = a.mk_fvar(3, u32_t);
            let eq = { let __hb_283 = mk_disk_close_fd(a, vd, vf); a.mk_eq_typed(disk, vd2, __hb_283) };
            { let __hb_281 = { let __hb_130 = a.mk_const0(C_OP_FS_CLOSE); a.mk_eq_typed(optag, vop, __hb_130) }; let __hb_282 = mk_c_exists(a, 3, u32_t, eq); mk_c_and(
                a,__hb_281,__hb_282,
            ) }
        };
        let c_rn = {
            let v1 = a.mk_fvar(3, nat);
            let v2 = a.mk_fvar(4, bs);
            let v3 = a.mk_fvar(5, nat);
            let v4 = a.mk_fvar(6, bs);
            let eq = { let __hb_280 = mk_disk_rename(a, vd, v1, v2, v3, v4); a.mk_eq_typed(disk, vd2, __hb_280) };
            let ex = { let __hb_279 = { let __hb_129 = { let __hb_38 = mk_c_exists(a, 6, bs, eq); mk_c_exists(a, 5, nat, __hb_38) }; mk_c_exists(a, 4, bs, __hb_129) }; mk_c_exists(
                a,
                3,
                nat,__hb_279,
            ) };
            { let __hb_278 = { let __hb_128 = a.mk_const0(C_OP_FS_RENAME); a.mk_eq_typed(optag, vop, __hb_128) }; mk_c_and(a, __hb_278, ex) }
        };
        let c_fd = {
            let vi = a.mk_fvar(3, nat);
            let eq = { let __hb_277 = mk_disk_fsync_dir(a, vd, vi); a.mk_eq_typed(disk, vd2, __hb_277) };
            { let __hb_275 = { let __hb_127 = a.mk_const0(C_OP_FS_FSYNC_DIR); a.mk_eq_typed(optag, vop, __hb_127) }; let __hb_276 = mk_c_exists(a, 3, nat, eq); mk_c_and(
                a,__hb_275,__hb_276,
            ) }
        };
        let c_lf = {
            let vev = a.mk_fvar(3, fe);
            let eq = { let __hb_274 = mk_disk_log_fault(a, vd, vev); a.mk_eq_typed(disk, vd2, __hb_274) };
            { let __hb_272 = { let __hb_126 = a.mk_const0(C_OP_LOG_FAULT); a.mk_eq_typed(optag, vop, __hb_126) }; let __hb_273 = mk_c_exists(a, 3, fe, eq); mk_c_and(
                a,__hb_272,__hb_273,
            ) }
        };
        let c_cr = {
            let vsc = a.mk_fvar(3, sc);
            let eq = { let __hb_271 = mk_crash_step(a, vd, vsc); a.mk_eq_typed(disk, vd2, __hb_271) };
            { let __hb_269 = { let __hb_125 = a.mk_const0(C_OP_CRASH); a.mk_eq_typed(optag, vop, __hb_125) }; let __hb_270 = mk_c_exists(a, 3, sc, eq); mk_c_and(
                a,__hb_269,__hb_270,
            ) }
        };
        let body = { let __hb_268 = { let __hb_124 = { let __hb_37 = { let __hb_12 = { let __hb_4 = { let __hb_2 = mk_c_or(a, c_lf, c_cr); mk_c_or(a, c_fd, __hb_2) }; mk_c_or(a, c_rn, __hb_4) }; mk_c_or(
                        a,
                        c_cl,__hb_12,
                    ) }; mk_c_or(
                    a,
                    c_ff,__hb_37,
                ) }; mk_c_or(
                a,
                c_sp,__hb_124,
            ) }; mk_c_or(
            a,
            c_wr,__hb_268,
        ) };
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
        let is_ino = { let __hb_267 = { let __hb_123 = mk_fst(cp.arena_mut(), nat, p_ns, vw); cp.arena_mut().mk_eq_typed(nat, __hb_123, vino) }; mk_lam(cp.arena_mut(), 2, dw, __hb_267) };
        let not_ino = { let __hb_266 = { let __hb_122 = { let __hb_36 = mk_fst(cp.arena_mut(), nat, p_ns, vw); cp.arena_mut().mk_eq_typed(nat, __hb_36, vino) }; mk_c_not(cp.arena_mut(), __hb_122) }; mk_lam(cp.arena_mut(), 2, dw, __hb_266) };
        let dw_cur = mk_disk_dirty_writes(cp.arena_mut(), vd);
        let vals = [
            mk_disk_inodes(cp.arena_mut(), vd),
            { let __hb_264 = mk_disk_durable_inodes(cp.arena_mut(), vd); let __hb_265 = mk_list_filter(cp.arena_mut(), dw, is_ino, dw_cur); mk_apply_write_list(cp.arena_mut(), __hb_264, __hb_265) },
            mk_list_filter(cp.arena_mut(), dw, not_ino, dw_cur),
            mk_disk_dir_entries(cp.arena_mut(), vd),
            mk_disk_durable_dir(cp.arena_mut(), vd),
            mk_disk_dirty_dirs(cp.arena_mut(), vd),
            mk_disk_open_fds(cp.arena_mut(), vd),
            mk_disk_fault_log(cp.arena_mut(), vd),
        ];
        let mk_d = mk_posix_disk(cp.arena_mut(), vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], vals[6], vals[7]);
        let unf_s = { let __hb_263 = mk_disk_fsync_file(cp.arena_mut(), vd, vino); cp.arena_mut().mk_eq_typed(disk, __hb_263, mk_d) };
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
        let is_ino = { let __hb_262 = { let __hb_121 = mk_fst(cp.arena_mut(), nat, p_ns, vw); cp.arena_mut().mk_eq_typed(nat, __hb_121, vino) }; mk_lam(cp.arena_mut(), 2, dw, __hb_262) };
        let not_ino = { let __hb_261 = { let __hb_120 = { let __hb_35 = mk_fst(cp.arena_mut(), nat, p_ns, vw); cp.arena_mut().mk_eq_typed(nat, __hb_35, vino) }; mk_c_not(cp.arena_mut(), __hb_120) }; mk_lam(cp.arena_mut(), 2, dw, __hb_261) };
        let dw_cur = mk_disk_dirty_writes(cp.arena_mut(), vd);
        let vals = [
            mk_disk_inodes(cp.arena_mut(), vd),
            { let __hb_259 = mk_disk_durable_inodes(cp.arena_mut(), vd); let __hb_260 = mk_list_filter(cp.arena_mut(), dw, is_ino, dw_cur); mk_apply_write_list(cp.arena_mut(), __hb_259, __hb_260) },
            mk_list_filter(cp.arena_mut(), dw, not_ino, dw_cur),
            mk_disk_dir_entries(cp.arena_mut(), vd),
            mk_disk_durable_dir(cp.arena_mut(), vd),
            mk_disk_dirty_dirs(cp.arena_mut(), vd),
            mk_disk_open_fds(cp.arena_mut(), vd),
            mk_disk_fault_log(cp.arena_mut(), vd),
        ];
        let mk_d = mk_posix_disk(cp.arena_mut(), vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], vals[6], vals[7]);
        let unf_s = { let __hb_258 = mk_disk_fsync_file(cp.arena_mut(), vd, vino); cp.arena_mut().mk_eq_typed(disk, __hb_258, mk_d) };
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
        let is_ino = { let __hb_257 = { let __hb_119 = mk_fst(cp.arena_mut(), nat, p_ns, vw); cp.arena_mut().mk_eq_typed(nat, __hb_119, vino) }; mk_lam(cp.arena_mut(), 2, dw, __hb_257) };
        let not_ino = { let __hb_256 = { let __hb_118 = { let __hb_34 = mk_fst(cp.arena_mut(), nat, p_ns, vw); cp.arena_mut().mk_eq_typed(nat, __hb_34, vino) }; mk_c_not(cp.arena_mut(), __hb_118) }; mk_lam(cp.arena_mut(), 2, dw, __hb_256) };
        let dw_cur = mk_disk_dirty_writes(cp.arena_mut(), vd);
        let rem = mk_list_filter(cp.arena_mut(), dw, not_ino, dw_cur);
        let vals = [
            mk_disk_inodes(cp.arena_mut(), vd),
            { let __hb_254 = mk_disk_durable_inodes(cp.arena_mut(), vd); let __hb_255 = mk_list_filter(cp.arena_mut(), dw, is_ino, dw_cur); mk_apply_write_list(cp.arena_mut(), __hb_254, __hb_255) },
            rem,
            mk_disk_dir_entries(cp.arena_mut(), vd),
            mk_disk_durable_dir(cp.arena_mut(), vd),
            mk_disk_dirty_dirs(cp.arena_mut(), vd),
            mk_disk_open_fds(cp.arena_mut(), vd),
            mk_disk_fault_log(cp.arena_mut(), vd),
        ];
        let mk_d = mk_posix_disk(cp.arena_mut(), vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], vals[6], vals[7]);
        let unf_s = { let __hb_253 = mk_disk_fsync_file(cp.arena_mut(), vd, vino); cp.arena_mut().mk_eq_typed(disk, __hb_253, mk_d) };
        let u = cp.ref_thm(disk_fsync_file_unfold, unf_s);
        let dw_c = cp.arena_mut().mk_const0(C_DISK_DIRTY_WRITES);
        let s1 = cp.app_eq(dw_c, u)?;
        let ftys = disk_field_tys(cp.arena_mut());
        let s2 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 2, C_MK_POSIX_DISK, C_DISK_DIRTY_WRITES, &ftys, &vals)?;
        let dw_eq = cp.trans(s1, s2)?; // dirty_writes (fsync_file d ino) = filter not_ino (dirty_writes d)

        let hyp = { let __hb_252 = { let __hb_117 = mk_disk_fsync_file(cp.arena_mut(), vd, vino); mk_disk_dirty_writes(cp.arena_mut(), __hb_117) }; mk_list_mem(cp.arena_mut(), dw, vz, __hb_252) };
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
            let lhs = { let __hb_251 = mk_list_filter(cp.arena_mut(), tv0, zp, zxs); mk_list_mem(cp.arena_mut(), tv0, zx, __hb_251) };
            let rhs = { let __hb_249 = cp.arena_mut().mk_app(zp, zx); let __hb_250 = mk_list_mem(cp.arena_mut(), tv0, zx, zxs); mk_c_and(cp.arena_mut(), __hb_249, __hb_250) };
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
        let is_dir = { let __hb_248 = { let __hb_116 = mk_fst(cp.arena_mut(), nat, p_bo, ve); cp.arena_mut().mk_eq_typed(nat, __hb_116, vdir) }; mk_lam(cp.arena_mut(), 2, dd, __hb_248) };
        let not_dir = { let __hb_247 = { let __hb_115 = { let __hb_33 = mk_fst(cp.arena_mut(), nat, p_bo, ve); cp.arena_mut().mk_eq_typed(nat, __hb_33, vdir) }; mk_c_not(cp.arena_mut(), __hb_115) }; mk_lam(cp.arena_mut(), 2, dd, __hb_247) };
        let dd_cur = mk_disk_dirty_dirs(cp.arena_mut(), vd);
        let vals = [
            mk_disk_inodes(cp.arena_mut(), vd),
            mk_disk_durable_inodes(cp.arena_mut(), vd),
            mk_disk_dirty_writes(cp.arena_mut(), vd),
            mk_disk_dir_entries(cp.arena_mut(), vd),
            { let __hb_245 = mk_disk_durable_dir(cp.arena_mut(), vd); let __hb_246 = mk_list_filter(cp.arena_mut(), dd, is_dir, dd_cur); mk_apply_dir_list(cp.arena_mut(), __hb_245, __hb_246) },
            mk_list_filter(cp.arena_mut(), dd, not_dir, dd_cur),
            mk_disk_open_fds(cp.arena_mut(), vd),
            mk_disk_fault_log(cp.arena_mut(), vd),
        ];
        let mk_d = mk_posix_disk(cp.arena_mut(), vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], vals[6], vals[7]);
        let unf_s = { let __hb_244 = mk_disk_fsync_dir(cp.arena_mut(), vd, vdir); cp.arena_mut().mk_eq_typed(disk, __hb_244, mk_d) };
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
            let is_dir = { let __hb_243 = { let __hb_114 = mk_fst(cp.arena_mut(), nat, p_bo, ve); cp.arena_mut().mk_eq_typed(nat, __hb_114, vdir) }; mk_lam(cp.arena_mut(), 2, dd, __hb_243) };
            let not_dir = { let __hb_242 = { let __hb_113 = { let __hb_32 = mk_fst(cp.arena_mut(), nat, p_bo, ve); cp.arena_mut().mk_eq_typed(nat, __hb_32, vdir) }; mk_c_not(cp.arena_mut(), __hb_113) }; mk_lam(cp.arena_mut(), 2, dd, __hb_242) };
            let dd_cur = mk_disk_dirty_dirs(cp.arena_mut(), vd);
            let vals = [
                mk_disk_inodes(cp.arena_mut(), vd),
                mk_disk_durable_inodes(cp.arena_mut(), vd),
                mk_disk_dirty_writes(cp.arena_mut(), vd),
                mk_disk_dir_entries(cp.arena_mut(), vd),
                { let __hb_240 = mk_disk_durable_dir(cp.arena_mut(), vd); let __hb_241 = mk_list_filter(cp.arena_mut(), dd, is_dir, dd_cur); mk_apply_dir_list(cp.arena_mut(), __hb_240, __hb_241) },
                mk_list_filter(cp.arena_mut(), dd, not_dir, dd_cur),
                mk_disk_open_fds(cp.arena_mut(), vd),
                mk_disk_fault_log(cp.arena_mut(), vd),
            ];
            let mk_d = mk_posix_disk(cp.arena_mut(), vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], vals[6], vals[7]);
            let unf_s = { let __hb_239 = mk_disk_fsync_dir(cp.arena_mut(), vd, vdir); cp.arena_mut().mk_eq_typed(disk, __hb_239, mk_d) };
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
            let h_clean_tm = { let __hb_238 = { let __hb_111 = { let __hb_31 = mk_disk_dirty_writes(cp.arena_mut(), vd); mk_list_mem(cp.arena_mut(), dw, vw, __hb_31) }; let __hb_112 = { let __hb_30 = { let __hb_11 = mk_fst(cp.arena_mut(), nat, p_ns, vw); cp.arena_mut().mk_eq_typed(nat, __hb_11, vino) }; mk_c_not(cp.arena_mut(), __hb_30) }; mk_c_imp(
                    cp.arena_mut(),__hb_111,__hb_112,
                ) }; mk_c_forall(
                cp.arena_mut(),
                3,
                dw,__hb_238,
            ) };
            let h_hon = cp.assume(h_honest_tm);
            let h_cln = cp.assume(h_clean_tm);

            let in_dw = { let __hb_237 = { let __hb_110 = mk_disk_dirty_writes(cp.arena_mut(), vd); mk_list_mem(cp.arena_mut(), dw, vw, __hb_110) }; mk_lam(cp.arena_mut(), 3, dw, __hb_237) };
            let f_writes = { let __hb_236 = mk_sched_writes(cp.arena_mut(), vs); mk_list_filter(cp.arena_mut(), dw, in_dw, __hb_236) };
            let dur_inodes_1 = { let __hb_235 = mk_disk_durable_inodes(cp.arena_mut(), vd); mk_apply_crash_writes(cp.arena_mut(), vs, __hb_235, f_writes) };
            let dur_inodes_2 = mk_apply_lying_corrupt(cp.arena_mut(), vs, dur_inodes_1);
            let in_dd = { let __hb_234 = { let __hb_109 = mk_disk_dirty_dirs(cp.arena_mut(), vd); mk_list_mem(cp.arena_mut(), dd, ve, __hb_109) }; mk_lam(cp.arena_mut(), 4, dd, __hb_234) };
            let d_dirs = { let __hb_233 = mk_sched_dirs(cp.arena_mut(), vs); mk_list_filter(cp.arena_mut(), dd, in_dd, __hb_233) };
            let dur_dir_1 = { let __hb_232 = mk_disk_durable_dir(cp.arena_mut(), vd); mk_apply_dir_list(cp.arena_mut(), __hb_232, d_dirs) };
            let empty_fds = { let __hb_231 = mk_none(cp.arena_mut(), fdt); cp.arena_mut().mk_abs(u32_t, __hb_231) };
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
            let cs_s = { let __hb_230 = mk_crash_step(cp.arena_mut(), vd, vs); cp.arena_mut().mk_eq_typed(disk, __hb_230, mk_c) };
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
                { let __hb_228 = mk_honest_drive(cp.arena_mut(), zs); let __hb_229 = { let __hb_108 = mk_apply_lying_corrupt(cp.arena_mut(), zs, zm); cp.arena_mut().mk_eq_typed(imap, __hb_108, zm) }; mk_c_imp(
                    cp.arena_mut(),__hb_228,__hb_229,
                ) }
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
                    let lhs = { let __hb_227 = mk_list_filter(cp.arena_mut(), tv0, zp, zxs); mk_list_mem(cp.arena_mut(), tv0, zx, __hb_227) };
                    let rhs = { let __hb_225 = cp.arena_mut().mk_app(zp, zx); let __hb_226 = mk_list_mem(cp.arena_mut(), tv0, zx, zxs); mk_c_and(cp.arena_mut(), __hb_225, __hb_226) };
                    cp.arena_mut().mk_eq_typed(b, lhs, rhs)
                };
                let pty_dw = cp.arena_mut().ty_fun(dw, b);
                let fm = { let __hb_224 = vec![(0, pty_dw, in_dw), (1, dw, vw), (2, dwl, mk_sched_writes(cp.arena_mut(), vs))]; cp.use_lemma(
                    lc.list_filter_mem,
                    fm_s,
                    vec![(0, dw)],__hb_224,
                )? };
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
                let h = { let __hb_223 = { let __hb_106 = mk_list_mem(cp.arena_mut(), dw, zw, zws); let __hb_107 = { let __hb_29 = { let __hb_10 = mk_fst(cp.arena_mut(), nat, p_ns, zw); cp.arena_mut().mk_eq_typed(nat, __hb_10, zj) }; mk_c_not(cp.arena_mut(), __hb_29) }; mk_c_imp(
                        cp.arena_mut(),__hb_106,__hb_107,
                    ) }; mk_c_forall(
                    cp.arena_mut(),
                    4,
                    dw,__hb_223,
                ) };
                let eq = { let __hb_221 = { let __hb_28 = { let __hb_105 = cp.arena_mut(); mk_apply_crash_writes(__hb_105, zs, zm, zws) }; cp.arena_mut().mk_app(__hb_28, zj) }; let __hb_222 = cp.arena_mut().mk_app(zm, zj); cp.arena_mut().mk_eq_typed(
                    ls4k,__hb_221,__hb_222,
                ) };
                mk_c_imp(cp.arena_mut(), h, eq)
            };
            let acpo = { let __hb_220 = vec![
                    (0, dwl, f_writes),
                    (1, sc, vs),
                    (2, imap, mk_disk_durable_inodes(cp.arena_mut(), vd)),
                    (3, nat, vino),
                ]; cp.use_lemma(
                apply_crash_writes_preserves_other,
                acpo_s,
                vec![],__hb_220,
            )? };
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
                let n = { let __hb_219 = mk_snd(a, nat, p_bo, e); mk_fst(a, bs, opt_ino, __hb_219) };
                mk_pair(a, nat, bs, d, n)
            };
            let h_clean_tm = { let __hb_218 = { let __hb_103 = { let __hb_27 = mk_disk_dirty_dirs(cp.arena_mut(), vd); mk_list_mem(cp.arena_mut(), dd, ve, __hb_27) }; let __hb_104 = { let __hb_26 = { let __hb_9 = mk_ekey(cp.arena_mut(), ve); cp.arena_mut().mk_eq_typed(dk, __hb_9, vk) }; mk_c_not(cp.arena_mut(), __hb_26) }; mk_c_imp(
                    cp.arena_mut(),__hb_103,__hb_104,
                ) }; mk_c_forall(
                cp.arena_mut(),
                4,
                dd,__hb_218,
            ) };
            let h_cln = cp.assume(h_clean_tm);

            let in_dw = { let __hb_217 = { let __hb_102 = mk_disk_dirty_writes(cp.arena_mut(), vd); mk_list_mem(cp.arena_mut(), dw, vw, __hb_102) }; mk_lam(cp.arena_mut(), 3, dw, __hb_217) };
            let f_writes = { let __hb_216 = mk_sched_writes(cp.arena_mut(), vs); mk_list_filter(cp.arena_mut(), dw, in_dw, __hb_216) };
            let dur_inodes_1 = { let __hb_215 = mk_disk_durable_inodes(cp.arena_mut(), vd); mk_apply_crash_writes(cp.arena_mut(), vs, __hb_215, f_writes) };
            let dur_inodes_2 = mk_apply_lying_corrupt(cp.arena_mut(), vs, dur_inodes_1);
            let in_dd = { let __hb_214 = { let __hb_101 = mk_disk_dirty_dirs(cp.arena_mut(), vd); mk_list_mem(cp.arena_mut(), dd, ve, __hb_101) }; mk_lam(cp.arena_mut(), 4, dd, __hb_214) };
            let d_dirs = { let __hb_213 = mk_sched_dirs(cp.arena_mut(), vs); mk_list_filter(cp.arena_mut(), dd, in_dd, __hb_213) };
            let dur_dir_1 = { let __hb_212 = mk_disk_durable_dir(cp.arena_mut(), vd); mk_apply_dir_list(cp.arena_mut(), __hb_212, d_dirs) };
            let empty_fds = { let __hb_211 = mk_none(cp.arena_mut(), fdt); cp.arena_mut().mk_abs(u32_t, __hb_211) };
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
            let cs_s = { let __hb_210 = mk_crash_step(cp.arena_mut(), vd, vs); cp.arena_mut().mk_eq_typed(disk, __hb_210, mk_c) };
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
                    let lhs = { let __hb_209 = mk_list_filter(cp.arena_mut(), tv0, zp, zxs); mk_list_mem(cp.arena_mut(), tv0, zx, __hb_209) };
                    let rhs = { let __hb_207 = cp.arena_mut().mk_app(zp, zx); let __hb_208 = mk_list_mem(cp.arena_mut(), tv0, zx, zxs); mk_c_and(cp.arena_mut(), __hb_207, __hb_208) };
                    cp.arena_mut().mk_eq_typed(b, lhs, rhs)
                };
                let pty_dd = cp.arena_mut().ty_fun(dd, b);
                let fm = { let __hb_206 = vec![(0, pty_dd, in_dd), (1, dd, ve), (2, ddl, mk_sched_dirs(cp.arena_mut(), vs))]; cp.use_lemma(
                    lc.list_filter_mem,
                    fm_s,
                    vec![(0, dd)],__hb_206,
                )? };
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
                let h = { let __hb_205 = { let __hb_99 = mk_list_mem(cp.arena_mut(), dd, ze, zds); let __hb_100 = { let __hb_25 = { let __hb_8 = mk_ekey(cp.arena_mut(), ze); cp.arena_mut().mk_eq_typed(dk, __hb_8, zk) }; mk_c_not(cp.arena_mut(), __hb_25) }; mk_c_imp(
                        cp.arena_mut(),__hb_99,__hb_100,
                    ) }; mk_c_forall(
                    cp.arena_mut(),
                    3,
                    dd,__hb_205,
                ) };
                let eq = { let __hb_203 = { let __hb_24 = { let __hb_98 = cp.arena_mut(); mk_apply_dir_list(__hb_98, zdm, zds) }; cp.arena_mut().mk_app(__hb_24, zk) }; let __hb_204 = cp.arena_mut().mk_app(zdm, zk); cp.arena_mut().mk_eq_typed(
                    opt_ino,__hb_203,__hb_204,
                ) };
                mk_c_imp(cp.arena_mut(), h, eq)
            };
            let adpo = { let __hb_202 = vec![
                    (0, ddl, d_dirs),
                    (1, dmap, mk_disk_durable_dir(cp.arena_mut(), vd)),
                    (2, dk, vk),
                ]; cp.use_lemma(
                apply_dir_list_preserves_other,
                adpo_s,
                vec![],__hb_202,
            )? };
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
        let body = { let __hb_201 = { let __hb_97 = { let __hb_23 = { let __hb_7 = mk_nil(a, u8_t); mk_cons(a, u8_t, b3, __hb_7) }; mk_cons(a, u8_t, b2, __hb_23) }; mk_cons(a, u8_t, b1, __hb_97) }; mk_cons(
            a,
            u8_t,
            b0,__hb_201,
        ) };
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
        let rhs = { let __hb_200 = { let __hb_96 = { let __hb_22 = { let __hb_6 = mk_nil(cp.arena_mut(), u8_t); mk_cons(cp.arena_mut(), u8_t, b3, __hb_6) }; mk_cons(cp.arena_mut(), u8_t, b2, __hb_22) }; mk_cons(cp.arena_mut(), u8_t, b1, __hb_96) }; mk_cons(
            cp.arena_mut(),
            u8_t,
            b0,__hb_200,
        ) };
        let u = { let __hb_199 = { let __hb_95 = mk_le4_to_bytes(cp.arena_mut(), vt); cp.arena_mut().mk_eq_typed(bs, __hb_95, rhs) }; cp.ref_thm(le4_to_bytes_unfold, __hb_199) };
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
        let l3 = { let __hb_198 = mk_nil(cp.arena_mut(), u8_t); mk_cons(cp.arena_mut(), u8_t, b3, __hb_198) };
        let l2 = mk_cons(cp.arena_mut(), u8_t, b2, l3);
        let l1 = mk_cons(cp.arena_mut(), u8_t, b1, l2);
        let l0 = mk_cons(cp.arena_mut(), u8_t, b0, l1);

        let u_enc = { let __hb_197 = { let __hb_94 = mk_le4_to_bytes(cp.arena_mut(), vt); cp.arena_mut().mk_eq_typed(bs, __hb_94, l0) }; cp.ref_thm(le4_to_bytes_unfold, __hb_197) };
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
            let rhs = { let __hb_196 = { let __hb_93 = mk_pair(cp.arena_mut(), u8_t, u8_t, zb2, zb3); mk_pair(cp.arena_mut(), u8_t, p2, zb1, __hb_93) }; mk_pair(
                cp.arena_mut(),
                u8_t,
                p3,
                zb0,__hb_196,
            ) };
            { let __hb_195 = mk_bytes_to_le4(cp.arena_mut(), zbs); cp.arena_mut().mk_eq_typed(b4, __hb_195, rhs) }
        };
        let s2 = cp.use_lemma(bytes_to_le4_unfold, u_dec_s, vec![], vec![(0, bs, l0)])?;

        let hoc_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let lt = ty_list(cp.arena_mut(), tv0);
            let zd = cp.arena_mut().mk_fvar(0, tv0);
            let ze = cp.arena_mut().mk_fvar(2, tv0);
            let zt = cp.arena_mut().mk_fvar(3, lt);
            { let __hb_194 = { let __hb_92 = mk_cons(cp.arena_mut(), tv0, ze, zt); mk_list_head_or(cp.arena_mut(), tv0, zd, __hb_92) }; cp.arena_mut().mk_eq_typed(tv0, __hb_194, ze) }
        };
        let tc_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let lt = ty_list(cp.arena_mut(), tv0);
            let ze = cp.arena_mut().mk_fvar(1, tv0);
            let zt = cp.arena_mut().mk_fvar(2, lt);
            { let __hb_193 = { let __hb_91 = mk_cons(cp.arena_mut(), tv0, ze, zt); mk_list_tail(cp.arena_mut(), tv0, __hb_91) }; cp.arena_mut().mk_eq_typed(lt, __hb_193, zt) }
        };
        let ho_z8 = {
            let c = cp.arena_mut().mk_const(C_LIST_HEAD_OR, vec![u8_t]);
            cp.arena_mut().mk_app(c, z8)
        };
        let tl_c = cp.arena_mut().mk_const(C_LIST_TAIL, vec![u8_t]);

        let e0 = cp.use_lemma(lc.list_head_or_cons, hoc_s, vec![(0, u8_t)], vec![(0, u8_t, z8), (2, u8_t, b0), (3, bs, l1)])?;
        let t1_eq = cp.use_lemma(lc.list_tail_cons, tc_s, vec![(0, u8_t)], vec![(1, u8_t, b0), (2, bs, l1)])?;
        let e1 = { let __hb_191 = cp.app_eq(ho_z8, t1_eq)?; let __hb_192 = cp.use_lemma(lc.list_head_or_cons, hoc_s, vec![(0, u8_t)], vec![(0, u8_t, z8), (2, u8_t, b1), (3, bs, l2)])?; cp.trans(__hb_191,__hb_192,
        )? };
        let t2_eq = { let __hb_189 = cp.app_eq(tl_c, t1_eq)?; let __hb_190 = cp.use_lemma(lc.list_tail_cons, tc_s, vec![(0, u8_t)], vec![(1, u8_t, b1), (2, bs, l2)])?; cp.trans(__hb_189,__hb_190,
        )? };
        let e2 = { let __hb_187 = cp.app_eq(ho_z8, t2_eq)?; let __hb_188 = cp.use_lemma(lc.list_head_or_cons, hoc_s, vec![(0, u8_t)], vec![(0, u8_t, z8), (2, u8_t, b2), (3, bs, l3)])?; cp.trans(__hb_187,__hb_188,
        )? };
        let t3_eq = { let __hb_185 = cp.app_eq(tl_c, t2_eq)?; let __hb_186 = cp.use_lemma(lc.list_tail_cons, tc_s, vec![(0, u8_t)], vec![(1, u8_t, b2), (2, bs, l3)])?; cp.trans(__hb_185,__hb_186,
        )? };
        let nil8 = mk_nil(cp.arena_mut(), u8_t);
        let e3 = { let __hb_183 = cp.app_eq(ho_z8, t3_eq)?; let __hb_184 = cp.use_lemma(lc.list_head_or_cons, hoc_s, vec![(0, u8_t)], vec![(0, u8_t, z8), (2, u8_t, b3), (3, bs, nil8)])?; cp.trans(__hb_183,__hb_184,
        )? };

        let p_c2 = cp.arena_mut().mk_const(C_PAIR, vec![u8_t, u8_t]);
        let p_c3 = cp.arena_mut().mk_const(C_PAIR, vec![u8_t, p2]);
        let p_c4 = cp.arena_mut().mk_const(C_PAIR, vec![u8_t, p3]);
        let eq_r2 = { let __hb_181 = cp.app2_eq(p_c2, e2, e3)?; let __hb_182 = cp.pair_surj(l, u8_t, u8_t, r2)?; cp.trans(__hb_181, __hb_182)? };
        let eq_r1 = { let __hb_179 = cp.app2_eq(p_c3, e1, eq_r2)?; let __hb_180 = cp.pair_surj(l, u8_t, p2, r1)?; cp.trans(__hb_179, __hb_180)? };
        let eq_t = { let __hb_177 = cp.app2_eq(p_c4, e0, eq_r1)?; let __hb_178 = cp.pair_surj(l, u8_t, p3, vt)?; cp.trans(__hb_177, __hb_178)? };
        cp.trans_chain(&[s1, s2, eq_t])
    })?;

    // LE8_TO_BYTES (lo4, hi4) := APPEND (LE4_TO_BYTES lo4) (LE4_TO_BYTES hi4)
    let le8_to_bytes_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let u8_t = ty_bv8(a);
        let b4 = ty_byte4(a);
        let b8 = ty_byte8(a);
        let vt = a.mk_fvar(0, b8);
        let lo = { let __hb_176 = mk_fst(a, b4, b4, vt); mk_le4_to_bytes(a, __hb_176) };
        let hi = { let __hb_175 = mk_snd(a, b4, b4, vt); mk_le4_to_bytes(a, __hb_175) };
        Ok({ let __hb_174 = mk_append(a, u8_t, lo, hi); mk_lam(a, 0, b8, __hb_174) })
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
        let lo = { let __hb_173 = mk_list_take(a, u8_t, n4, vbs); mk_bytes_to_le4(a, __hb_173) };
        let hi = { let __hb_172 = mk_list_drop(a, u8_t, n4, vbs); mk_bytes_to_le4(a, __hb_172) };
        Ok({ let __hb_171 = mk_pair(a, b4, b4, lo, hi); mk_lam(a, 0, bs, __hb_171) })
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
        let u = { let __hb_170 = { let __hb_89 = mk_le8_to_bytes(cp.arena_mut(), vt); let __hb_90 = mk_append(cp.arena_mut(), u8_t, lo_bs, hi_bs); cp.arena_mut().mk_eq_typed(bs, __hb_89, __hb_90) }; cp.ref_thm(
            le8_to_bytes_unfold,__hb_170,
        ) };
        let len_c = cp.arena_mut().mk_const(C_LIST_LEN, vec![u8_t]);
        let s1 = cp.app_eq(len_c, u)?;
        let la_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let l0 = ty_list(cp.arena_mut(), tv0);
            let zx = cp.arena_mut().mk_fvar(0, l0);
            let zy = cp.arena_mut().mk_fvar(1, l0);
            { let __hb_168 = { let __hb_88 = mk_append(cp.arena_mut(), tv0, zx, zy); mk_list_len(cp.arena_mut(), tv0, __hb_88) }; let __hb_169 = { let __hb_86 = mk_list_len(cp.arena_mut(), tv0, zx); let __hb_87 = mk_list_len(cp.arena_mut(), tv0, zy); mk_nat_add(cp.arena_mut(), __hb_86, __hb_87) }; cp.arena_mut().mk_eq_typed(
                nat,__hb_168,__hb_169,
            ) }
        };
        let s2 = cp.use_lemma(lc.list_len_append, la_s, vec![(0, u8_t)], vec![(0, bs, lo_bs), (1, bs, hi_bs)])?;
        let n4 = mk_nat_numeral(cp.arena_mut(), 4);
        let l4_s = {
            let zt = cp.arena_mut().mk_fvar(0, b4);
            { let __hb_167 = { let __hb_85 = mk_le4_to_bytes(cp.arena_mut(), zt); mk_list_len(cp.arena_mut(), u8_t, __hb_85) }; cp.arena_mut().mk_eq_typed(nat, __hb_167, n4) }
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

        let u_enc = { let __hb_166 = { let __hb_84 = mk_le8_to_bytes(cp.arena_mut(), vt); cp.arena_mut().mk_eq_typed(bs, __hb_84, app) }; cp.ref_thm(le8_to_bytes_unfold, __hb_166) };
        let b2l8_c = cp.arena_mut().mk_const0(C_BYTES_TO_LE8);
        let s1 = cp.app_eq(b2l8_c, u_enc)?;
        let u_dec_s = {
            let zbs = cp.arena_mut().mk_fvar(0, bs);
            let rhs = { let __hb_164 = { let __hb_83 = mk_list_take(cp.arena_mut(), u8_t, n4, zbs); mk_bytes_to_le4(cp.arena_mut(), __hb_83) }; let __hb_165 = { let __hb_82 = mk_list_drop(cp.arena_mut(), u8_t, n4, zbs); mk_bytes_to_le4(cp.arena_mut(), __hb_82) }; mk_pair(
                cp.arena_mut(),
                b4,
                b4,__hb_164,__hb_165,
            ) };
            { let __hb_163 = mk_bytes_to_le8(cp.arena_mut(), zbs); cp.arena_mut().mk_eq_typed(b8, __hb_163, rhs) }
        };
        let s2 = cp.use_lemma(bytes_to_le8_unfold, u_dec_s, vec![], vec![(0, bs, app)])?;

        let l4_s = {
            let zt = cp.arena_mut().mk_fvar(0, b4);
            { let __hb_162 = { let __hb_81 = mk_le4_to_bytes(cp.arena_mut(), zt); mk_list_len(cp.arena_mut(), u8_t, __hb_81) }; cp.arena_mut().mk_eq_typed(nat, __hb_162, n4) }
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
            { let __hb_161 = { let __hb_79 = mk_list_len(cp.arena_mut(), tv0, zx); let __hb_80 = mk_append(cp.arena_mut(), tv0, zx, zy); mk_list_take(cp.arena_mut(), tv0, __hb_79, __hb_80) }; cp.arena_mut().mk_eq_typed(l0, __hb_161, zx) }
        };
        let dr_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let l0 = ty_list(cp.arena_mut(), tv0);
            let zx = cp.arena_mut().mk_fvar(0, l0);
            let zy = cp.arena_mut().mk_fvar(1, l0);
            { let __hb_160 = { let __hb_77 = mk_list_len(cp.arena_mut(), tv0, zx); let __hb_78 = mk_append(cp.arena_mut(), tv0, zx, zy); mk_list_drop(cp.arena_mut(), tv0, __hb_77, __hb_78) }; cp.arena_mut().mk_eq_typed(l0, __hb_160, zy) }
        };
        let tk_eq = { let __hb_158 = cp.app2_eq(take_c, l_lo_s, r_app)?; let __hb_159 = cp.use_lemma(lc.list_take_append_len, tk_s, vec![(0, u8_t)], vec![(0, bs, lo_bs), (1, bs, hi_bs)])?; cp.trans(__hb_158,__hb_159,
        )? };
        let dr_eq = { let __hb_156 = cp.app2_eq(drop_c, l_lo_s, r_app)?; let __hb_157 = cp.use_lemma(lc.list_drop_append_len, dr_s, vec![(0, u8_t)], vec![(0, bs, lo_bs), (1, bs, hi_bs)])?; cp.trans(__hb_156,__hb_157,
        )? };
        let rt4_s = {
            let zt = cp.arena_mut().mk_fvar(0, b4);
            { let __hb_155 = { let __hb_76 = mk_le4_to_bytes(cp.arena_mut(), zt); mk_bytes_to_le4(cp.arena_mut(), __hb_76) }; cp.arena_mut().mk_eq_typed(b4, __hb_155, zt) }
        };
        let b2l4_c = cp.arena_mut().mk_const0(C_BYTES_TO_LE4);
        let lo_rt = { let __hb_153 = cp.app_eq(b2l4_c, tk_eq)?; let __hb_154 = cp.use_lemma(le4_bytes_roundtrip, rt4_s, vec![], vec![(0, b4, lo4)])?; cp.trans(__hb_153,__hb_154,
        )? };
        let hi_rt = { let __hb_151 = cp.app_eq(b2l4_c, dr_eq)?; let __hb_152 = cp.use_lemma(le4_bytes_roundtrip, rt4_s, vec![], vec![(0, b4, hi4)])?; cp.trans(__hb_151,__hb_152,
        )? };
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
        let ep_bs = { let __hb_150 = mk_u64_to_le8(a, ve); mk_le8_to_bytes(a, __hb_150) };
        let sq_bs = { let __hb_149 = mk_u64_to_le8(a, vs); mk_le8_to_bytes(a, __hb_149) };
        let pv_bs = mk_rep_digest128(a, vp);
        let plen_bs = { let __hb_148 = { let __hb_75 = { let __hb_21 = mk_list_len(a, u8_t, vpl); mk_bv32_of_nat(a, __hb_21) }; mk_u32_to_le4(a, __hb_75) }; mk_le4_to_bytes(a, __hb_148) };
        let body = { let __hb_147 = { let __hb_74 = { let __hb_20 = mk_append(a, u8_t, plen_bs, vpl); mk_append(a, u8_t, pv_bs, __hb_20) }; mk_append(
                a,
                u8_t,
                sq_bs,__hb_74,
            ) }; mk_append(
            a,
            u8_t,
            ep_bs,__hb_147,
        ) };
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
        Ok({ let __hb_146 = mk_append(a, u8_t, tag, bd); mk_lam_many(
            a,
            &[(0, u64_t), (1, u64_t), (2, d128), (3, bs)],__hb_146,
        ) })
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
        let body = { let __hb_145 = mk_append(a, u8_t, bd, db); mk_append(a, u8_t, magic, __hb_145) };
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
        let dig = { let __hb_144 = mk_disk_blk_preimage(a, ve, vs, vp, vpl); a.mk_app(vh, __hb_144) };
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
        let plen = { let __hb_143 = { let __hb_73 = mk_bytes_to_le4(a, pl_len_bs); mk_le4_to_u32(a, __hb_73) }; mk_bv32_rep(a, __hb_143) };
        let pl_bs = mk_list_take(a, u8_t, plen, r5);
        let r6 = mk_list_drop(a, u8_t, plen, r5);
        let dig_bs = mk_list_take(a, u8_t, n128, r6);

        let g1 = { let __hb_142 = a.mk_const0(C_MAGIC_WLOG); a.mk_eq_typed(bs, magic_bs, __hb_142) };
        let g2 = { let __hb_141 = mk_list_len(a, u8_t, ep_bs); a.mk_eq_typed(nat, __hb_141, n8) };
        let g3 = { let __hb_140 = mk_list_len(a, u8_t, sq_bs); a.mk_eq_typed(nat, __hb_140, n8) };
        let g4 = { let __hb_139 = mk_list_len(a, u8_t, pv_bs); a.mk_eq_typed(nat, __hb_139, n128) };
        let g5 = { let __hb_138 = mk_list_len(a, u8_t, pl_len_bs); a.mk_eq_typed(nat, __hb_138, n4) };
        let g6 = { let __hb_137 = mk_list_len(a, u8_t, pl_bs); a.mk_eq_typed(nat, __hb_137, plen) };
        let g7 = { let __hb_136 = mk_list_len(a, u8_t, dig_bs); a.mk_eq_typed(nat, __hb_136, n128) };
        let ok = { let __hb_135 = { let __hb_72 = { let __hb_19 = { let __hb_5 = { let __hb_3 = mk_c_and(a, g6, g7); mk_c_and(a, g5, __hb_3) }; mk_c_and(a, g4, __hb_5) }; mk_c_and(a, g3, __hb_19) }; mk_c_and(
                a,
                g2,__hb_72,
            ) }; mk_c_and(
            a,
            g1,__hb_135,
        ) };

        let ep = { let __hb_134 = mk_bytes_to_le8(a, ep_bs); mk_le8_to_u64(a, __hb_134) };
        let sq = { let __hb_133 = mk_bytes_to_le8(a, sq_bs); mk_le8_to_u64(a, __hb_133) };
        let pv = mk_abs_digest128(a, pv_bs);
        let dg = mk_abs_digest128(a, dig_bs);
        let p3 = mk_pair(a, bs, d128, pl_bs, dg);
        let p2 = { let __hb_132 = ty_pair(a, bs, d128); mk_pair(a, d128, __hb_132, pv, p3) };
        let p1 = { let __hb_131 = { let __hb_71 = ty_pair(a, bs, d128); ty_pair(a, d128, __hb_71) }; mk_pair(a, u64_t, __hb_131, sq, p2) };
        let tup = { let __hb_130 = { let __hb_70 = { let __hb_18 = ty_pair(a, bs, d128); ty_pair(a, d128, __hb_18) }; ty_pair(a, u64_t, __hb_70) }; mk_pair(a, u64_t, __hb_130, ep, p1) };
        let body = { let __hb_128 = mk_some(a, parsed_t, tup); let __hb_129 = mk_none(a, parsed_t); mk_c_cond(a, opt_p, ok, __hb_128, __hb_129) };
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
        let u_s = { let __hb_127 = mk_parse_disk_blk(cp.arena_mut(), raw_v0); cp.arena_mut().mk_eq_typed(opt_p, __hb_127, unf_rhs) };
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
                let _vk = cp.arena_mut().mk_fvar(2, nat);
                let vrec = cp.arena_mut().mk_fvar(3, ll);
                let vys = cp.arena_mut().mk_fvar(4, bs);
                let vh = cp.arena_mut().mk_fvar(5, u8_t);
                let base_fn = mk_lam(cp.arena_mut(), 4, bs, nil8);
                let hopt = mk_list_head_opt(cp.arena_mut(), u8_t, vys);
                let tail_y = mk_list_tail(cp.arena_mut(), u8_t, vys);
                let on_some = { let __hb_126 = { let __hb_69 = cp.arena_mut().mk_app(vrec, tail_y); mk_cons(cp.arena_mut(), u8_t, vh, __hb_69) }; mk_lam(cp.arena_mut(), 5, u8_t, __hb_126) };
                let oc = mk_opt_case(cp.arena_mut(), u8_t, bs, hopt, nil8, on_some);
                let step_fn = mk_lam_many(cp.arena_mut(), &[(2, nat), (3, ll), (4, bs)], oc);
                let unf_tk_s = {
                    let tv0 = cp.arena_mut().ty_var(0);
                    let l0 = ty_list(cp.arena_mut(), tv0);
                    let ll0 = cp.arena_mut().ty_fun(l0, l0);
                    let zn = cp.arena_mut().mk_fvar(0, nat);
                    let zxs = cp.arena_mut().mk_fvar(1, l0);
                    let _zk = cp.arena_mut().mk_fvar(2, nat);
                    let zrec = cp.arena_mut().mk_fvar(3, ll0);
                    let zys = cp.arena_mut().mk_fvar(4, l0);
                    let zh = cp.arena_mut().mk_fvar(5, tv0);
                    let nil0 = mk_nil(cp.arena_mut(), tv0);
                    let bf = mk_lam(cp.arena_mut(), 4, l0, nil0);
                    let ho = mk_list_head_opt(cp.arena_mut(), tv0, zys);
                    let ty_l = mk_list_tail(cp.arena_mut(), tv0, zys);
                    let os = { let __hb_125 = { let __hb_68 = cp.arena_mut().mk_app(zrec, ty_l); mk_cons(cp.arena_mut(), tv0, zh, __hb_68) }; mk_lam(cp.arena_mut(), 5, tv0, __hb_125) };
                    let ocv = mk_opt_case(cp.arena_mut(), tv0, l0, ho, nil0, os);
                    let sf = mk_lam_many(cp.arena_mut(), &[(2, nat), (3, ll0), (4, l0)], ocv);
                    { let __hb_123 = mk_list_take(cp.arena_mut(), tv0, zn, zxs); let __hb_124 = { let __hb_17 = { let __hb_67 = cp.arena_mut(); mk_nat_rec(__hb_67, ll0, bf, sf, zn) }; cp.arena_mut().mk_app(__hb_17, zxs) }; cp.arena_mut().mk_eq_typed(
                        l0,__hb_123,__hb_124,
                    ) }
                };
                let n3_un = cp.mk_nat_unary(3);
                let n4_eq_s3 = cp.prove_numeral_eq_unary(na, 4)?; // 4 = Suc (Suc (Suc (Suc 0)))
                let take_c = cp.arena_mut().mk_const(C_LIST_TAKE, vec![u8_t]);
                let r_nil = cp.refl(nil8)?;
                let p0 = cp.app2_eq(take_c, n4_eq_s3, r_nil)?;
                let s3 = mk_nat_suc(cp.arena_mut(), n3_un);
                let p1 = cp.use_lemma(lc.list_take_unfold, unf_tk_s, vec![(0, u8_t)], vec![(0, nat, s3), (1, bs, nil8)])?;
                let p2 = { let __hb_122 = cp.nat_rec_suc(na, ll, base_fn, step_fn, n3_un)?; cp.mk_comb(__hb_122, r_nil)? };
                let rec_3 = mk_nat_rec(cp.arena_mut(), ll, base_fn, step_fn, n3_un);
                let p3 = cp.beta_reduce_n(step_fn, &[n3_un, rec_3, nil8])?;
                let hon_s = {
                    let tv0 = cp.arena_mut().ty_var(0);
                    let o0 = ty_option(cp.arena_mut(), tv0);
                    { let __hb_120 = { let __hb_66 = mk_nil(cp.arena_mut(), tv0); mk_list_head_opt(cp.arena_mut(), tv0, __hb_66) }; let __hb_121 = mk_none(cp.arena_mut(), tv0); cp.arena_mut().mk_eq_typed(o0, __hb_120, __hb_121) }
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
            let nil_eq_magic = { let __hb_119 = cp.sym(tk4_nil)?; cp.trans(__hb_119, h_g1)? };
            let magic_lit = mk_byte_list_lit(cp.arena_mut(), b"WLOG");
            let mc = cp.arena_mut().mk_const0(C_MAGIC_WLOG);
            let md = { let __hb_118 = cp.arena_mut().mk_eq_typed(bs, mc, magic_lit); cp.ref_thm(magic_wlog_def, __hb_118) };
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
        let hyp = { let __hb_117 = cp.arena_mut().mk_const0(C_BV32_MOD); mk_nat_lt(cp.arena_mut(), len_pl, __hb_117) };
        let h_lt = cp.assume(hyp);

        let magic = cp.arena_mut().mk_const0(C_MAGIC_WLOG);
        let ep_bs = { let __hb_116 = mk_u64_to_le8(cp.arena_mut(), ve); mk_le8_to_bytes(cp.arena_mut(), __hb_116) };
        let sq_bs = { let __hb_115 = mk_u64_to_le8(cp.arena_mut(), vs); mk_le8_to_bytes(cp.arena_mut(), __hb_115) };
        let pv_bs = mk_rep_digest128(cp.arena_mut(), vp);
        let plen_bs = { let __hb_114 = { let __hb_65 = mk_bv32_of_nat(cp.arena_mut(), len_pl); mk_u32_to_le4(cp.arena_mut(), __hb_65) }; mk_le4_to_bytes(cp.arena_mut(), __hb_114) };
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
        let raw_orig = { let __hb_113 = mk_disk_blk_frame(cp.arena_mut(), ve, vs, vp, vpl, vd); mk_append(cp.arena_mut(), u8_t, __hb_113, vpad) };
        let assoc_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let l0 = ty_list(cp.arena_mut(), tv0);
            let zx = cp.arena_mut().mk_fvar(0, l0);
            let zy = cp.arena_mut().mk_fvar(1, l0);
            let zz = cp.arena_mut().mk_fvar(2, l0);
            { let __hb_111 = { let __hb_64 = mk_append(cp.arena_mut(), tv0, zx, zy); mk_append(cp.arena_mut(), tv0, __hb_64, zz) }; let __hb_112 = { let __hb_63 = mk_append(cp.arena_mut(), tv0, zy, zz); mk_append(cp.arena_mut(), tv0, zx, __hb_63) }; cp.arena_mut().mk_eq_typed(
                l0,__hb_111,__hb_112,
            ) }
        };
        let app_c = cp.arena_mut().mk_const(C_APPEND, vec![u8_t]);
        let raw_eq_s0 = {
            let bd = mk_disk_blk_body(cp.arena_mut(), ve, vs, vp, vpl);
            let uf_s = { let __hb_109 = mk_disk_blk_frame(cp.arena_mut(), ve, vs, vp, vpl, vd); let __hb_110 = { let __hb_62 = mk_append(cp.arena_mut(), u8_t, bd, dig_bs); mk_append(cp.arena_mut(), u8_t, magic, __hb_62) }; cp.arena_mut().mk_eq_typed(
                bs,__hb_109,__hb_110,
            ) };
            let uf = cp.ref_thm(disk_blk_frame_unfold, uf_s);
            let r_pad = cp.refl(vpad)?;
            let e1 = cp.app2_eq(app_c, uf, r_pad)?;
            let bd_dig = mk_append(cp.arena_mut(), u8_t, bd, dig_bs);
            let e2 = cp.use_lemma(lc.list_append_assoc, assoc_s, vec![(0, u8_t)], vec![(0, bs, magic), (1, bs, bd_dig), (2, bs, vpad)])?;
            let e3_in = cp.use_lemma(lc.list_append_assoc, assoc_s, vec![(0, u8_t)], vec![(0, bs, bd), (1, bs, dig_bs), (2, bs, vpad)])?;
            let ub_s = { let __hb_108 = { let __hb_61 = { let __hb_16 = { let __hb_4 = mk_append(cp.arena_mut(), u8_t, plen_bs, vpl); mk_append(cp.arena_mut(), u8_t, pv_bs, __hb_4) }; mk_append(cp.arena_mut(), u8_t, sq_bs, __hb_16) }; mk_append(cp.arena_mut(), u8_t, ep_bs, __hb_61) }; cp.arena_mut().mk_eq_typed(
                bs,
                bd,__hb_108,
            ) };
            let ub = cp.ref_thm(disk_blk_body_unfold, ub_s);
            let r_s6 = cp.refl(s6)?;
            let e4_in = cp.app2_eq(app_c, ub, r_s6)?;
            // Re-associate 4 nested appends on the left
            let t_pl = mk_append(cp.arena_mut(), u8_t, plen_bs, vpl);
            let t_pv = mk_append(cp.arena_mut(), u8_t, pv_bs, t_pl);
            let t_sq = mk_append(cp.arena_mut(), u8_t, sq_bs, t_pv);
            let a1 = cp.use_lemma(lc.list_append_assoc, assoc_s, vec![(0, u8_t)], vec![(0, bs, ep_bs), (1, bs, t_sq), (2, bs, s6)])?;
            let a2 = { let __hb_106 = cp.refl(ep_bs)?; let __hb_107 = cp.use_lemma(lc.list_append_assoc, assoc_s, vec![(0, u8_t)], vec![(0, bs, sq_bs), (1, bs, t_pv), (2, bs, s6)])?; cp.app2_eq(app_c, __hb_106, __hb_107)? };
            let a3 = { let __hb_104 = cp.refl(ep_bs)?; let __hb_105 = { let __hb_59 = cp.refl(sq_bs)?; let __hb_60 = cp.use_lemma(lc.list_append_assoc, assoc_s, vec![(0, u8_t)], vec![(0, bs, pv_bs), (1, bs, t_pl), (2, bs, s6)])?; cp.app2_eq(app_c, __hb_59, __hb_60)? }; cp.app2_eq(app_c, __hb_104, __hb_105)? };
            let a4 = { let __hb_102 = cp.refl(ep_bs)?; let __hb_103 = { let __hb_57 = cp.refl(sq_bs)?; let __hb_58 = { let __hb_14 = cp.refl(pv_bs)?; let __hb_15 = cp.use_lemma(lc.list_append_assoc, assoc_s, vec![(0, u8_t)], vec![(0, bs, plen_bs), (1, bs, vpl), (2, bs, s6)])?; cp.app2_eq(app_c, __hb_14, __hb_15)? }; cp.app2_eq(app_c, __hb_57, __hb_58)? }; cp.app2_eq(app_c, __hb_102, __hb_103)? };
            let rhs_all = cp.trans_chain(&[e3_in, e4_in, a1, a2, a3, a4])?;
            let e_m = { let __hb_101 = cp.refl(magic)?; cp.app2_eq(app_c, __hb_101, rhs_all)? };
            cp.trans_chain(&[e1, e2, e_m])?
        };

        let parse_c = cp.arena_mut().mk_const0(C_PARSE_DISK_BLK);
        let p0 = cp.app_eq(parse_c, raw_eq_s0)?;

        // Unfold PARSE_DISK_BLK s0
        let raw_rhs = parse_rhs(cp.arena_mut())?;
        let zv = cp.arena_mut().mk_fvar(0, bs);
        let b_unf = cp.beta(raw_rhs, zv)?;
        let (_, _, unf_rhs) = cp.arena().dest_eq(b_unf.concl)?;
        let pu_s = { let __hb_100 = mk_parse_disk_blk(cp.arena_mut(), zv); cp.arena_mut().mk_eq_typed(opt_p, __hb_100, unf_rhs) };
        let pu = cp.use_lemma(parse_disk_blk_unfold, pu_s, vec![], vec![(0, bs, s0)])?;

        // Helper for take/drop on `APPEND head tail` given `len_eq : LIST_LEN head = k`
        let take_c = cp.arena_mut().mk_const(C_LIST_TAKE, vec![u8_t]);
        let drop_c = cp.arena_mut().mk_const(C_LIST_DROP, vec![u8_t]);
        let tk_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let l0 = ty_list(cp.arena_mut(), tv0);
            let zx = cp.arena_mut().mk_fvar(0, l0);
            let zy = cp.arena_mut().mk_fvar(1, l0);
            { let __hb_99 = { let __hb_55 = mk_list_len(cp.arena_mut(), tv0, zx); let __hb_56 = mk_append(cp.arena_mut(), tv0, zx, zy); mk_list_take(cp.arena_mut(), tv0, __hb_55, __hb_56) }; cp.arena_mut().mk_eq_typed(l0, __hb_99, zx) }
        };
        let dr_s = {
            let tv0 = cp.arena_mut().ty_var(0);
            let l0 = ty_list(cp.arena_mut(), tv0);
            let zx = cp.arena_mut().mk_fvar(0, l0);
            let zy = cp.arena_mut().mk_fvar(1, l0);
            { let __hb_98 = { let __hb_53 = mk_list_len(cp.arena_mut(), tv0, zx); let __hb_54 = mk_append(cp.arena_mut(), tv0, zx, zy); mk_list_drop(cp.arena_mut(), tv0, __hb_53, __hb_54) }; cp.arena_mut().mk_eq_typed(l0, __hb_98, zy) }
        };
        let split_step = |cp: &mut CombProof, k_eq_len: Step, head: TermId, tail: TermId, stream_eq: Step| -> Result<(Step, Step), CombError> {
            let a1 = cp.app2_eq(take_c, k_eq_len, stream_eq)?;
            let u1 = cp.use_lemma(lc.list_take_append_len, tk_s, vec![(0, u8_t)], vec![(0, bs, head), (1, bs, tail)])?;
            let tk = cp.trans(a1, u1)?;
            let a2 = cp.app2_eq(drop_c, k_eq_len, stream_eq)?;
            let u2 = cp.use_lemma(lc.list_drop_append_len, dr_s, vec![(0, u8_t)], vec![(0, bs, head), (1, bs, tail)])?;
            let dr = cp.trans(a2, u2)?;
            Ok((tk, dr))
        };

        let len_magic_tm = {
            let a = cp.arena_mut();
            let l = mk_list_len(a, u8_t, magic);
            a.mk_eq_typed(nat, l, n4)
        };
        let len_magic = cp.ref_thm(magic_wlog_len, len_magic_tm);
        let l8_s = {
            let a = cp.arena_mut();
            let zt = a.mk_fvar(0, b8);
            let bs8 = mk_le8_to_bytes(a, zt);
            let l = mk_list_len(a, u8_t, bs8);
            a.mk_eq_typed(nat, l, n8)
        };
        let ep_le8 = mk_u64_to_le8(cp.arena_mut(), ve);
        let len_ep = cp.use_lemma(le8_bytes_len, l8_s, vec![], vec![(0, b8, ep_le8)])?;
        let sq_le8 = mk_u64_to_le8(cp.arena_mut(), vs);
        let len_sq = cp.use_lemma(le8_bytes_len, l8_s, vec![], vec![(0, b8, sq_le8)])?;
        let ld128_s = {
            let a = cp.arena_mut();
            let zd = a.mk_fvar(0, d128);
            let r = mk_rep_digest128(a, zd);
            let l = mk_list_len(a, u8_t, r);
            a.mk_eq_typed(nat, l, n128)
        };
        let len_pv = cp.use_lemma(ct.digest128_len, ld128_s, vec![], vec![(0, d128, vp)])?;
        let len_dg = cp.use_lemma(ct.digest128_len, ld128_s, vec![], vec![(0, d128, vd)])?;
        let l4_s = {
            let a = cp.arena_mut();
            let zt = a.mk_fvar(0, b4);
            let bs4 = mk_le4_to_bytes(a, zt);
            let l = mk_list_len(a, u8_t, bs4);
            a.mk_eq_typed(nat, l, n4)
        };
        let pl_bv32_tmp = mk_bv32_of_nat(cp.arena_mut(), len_pl);
        let pl_le4_tmp = mk_u32_to_le4(cp.arena_mut(), pl_bv32_tmp);
        let len_pl_hdr = cp.use_lemma(le4_bytes_len, l4_s, vec![], vec![(0, b4, pl_le4_tmp)])?;

        let r_s0 = cp.refl(s0)?;
        let lm_s = cp.sym(len_magic)?;
        let (f_magic, r1_eq) = split_step(cp, lm_s, magic, s1, r_s0)?;
        let le_s = cp.sym(len_ep)?;
        let (f_ep, r2_eq) = split_step(cp, le_s, ep_bs, s2, r1_eq)?;
        let ls_s = cp.sym(len_sq)?;
        let (f_sq, r3_eq) = split_step(cp, ls_s, sq_bs, s3, r2_eq)?;
        let lp_s = cp.sym(len_pv)?;
        let (f_pv, r4_eq) = split_step(cp, lp_s, pv_bs, s4, r3_eq)?;
        let lph_s = cp.sym(len_pl_hdr)?;
        let (f_plen_bs, r5_eq) = split_step(cp, lph_s, plen_bs, s5, r4_eq)?;

        // Decode plen = len_pl (since len_pl < BV32_MOD)
        let rt4_s = {
            let a = cp.arena_mut();
            let zt = a.mk_fvar(0, b4);
            let l4b = mk_le4_to_bytes(a, zt);
            let rt = mk_bytes_to_le4(a, l4b);
            a.mk_eq_typed(b4, rt, zt)
        };
        let le4_u32_s = {
            let a = cp.arena_mut();
            let zx = a.mk_fvar(0, u32_t);
            let u4 = mk_u32_to_le4(a, zx);
            let rt = mk_le4_to_u32(a, u4);
            a.mk_eq_typed(u32_t, rt, zx)
        };
        let bv32_rep_of_s = {
            let a = cp.arena_mut();
            let zn = a.mk_fvar(0, nat);
            let ofn = mk_bv32_of_nat(a, zn);
            let lhs = mk_bv32_rep(a, ofn);
            let m = a.mk_const0(C_BV32_MOD);
            let rhs = crate::godel_switch::mk_nat_mod(a, zn, m);
            a.mk_eq_typed(nat, lhs, rhs)
        };
        let b2l4_c = cp.arena_mut().mk_const0(C_BYTES_TO_LE4);
        let l4u_c = cp.arena_mut().mk_const0(crate::bv::C_LE4_TO_U32);
        let r32_c = cp.arena_mut().mk_const0(crate::bv::C_REP_BV32);
        let plen_bv32 = mk_bv32_of_nat(cp.arena_mut(), len_pl);
        let plen_le4 = mk_u32_to_le4(cp.arena_mut(), plen_bv32);
        let bv32_mod_c = cp.arena_mut().mk_const0(C_BV32_MOD);
        let p_s1a = cp.app_eq(b2l4_c, f_plen_bs)?;
        let p_s1b = cp.use_lemma(le4_bytes_roundtrip, rt4_s, vec![], vec![(0, b4, plen_le4)])?;
        let p_s1c = cp.trans(p_s1a, p_s1b)?;
        let p_s1d = cp.app_eq(l4u_c, p_s1c)?;
        let p_s1 = cp.app_eq(r32_c, p_s1d)?;
        let p_s2a = cp.use_lemma(bv.le4_to_u32_u32_to_le4, le4_u32_s, vec![], vec![(0, u32_t, plen_bv32)])?;
        let p_s2 = cp.app_eq(r32_c, p_s2a)?;
        let p_s3 = cp.use_lemma(bv.bv32.rep_of_nat, bv32_rep_of_s, vec![], vec![(0, nat, len_pl)])?;
        let p_s4 = cp.nat_mod_of_lt(na, len_pl, bv32_mod_c, h_lt)?;
        let plen_eq_len_pl = cp.trans_chain(&[p_s1, p_s2, p_s3, p_s4])?;

        let (f_pl, r6_eq) = split_step(cp, plen_eq_len_pl, vpl, s6, r5_eq)?;
        let ldg_s = cp.sym(len_dg)?;
        let (f_dg, _) = split_step(cp, ldg_s, dig_bs, vpad, r6_eq)?;

        // Prove all 7 guard conjuncts hold!
        let len_c = cp.arena_mut().mk_const(C_LIST_LEN, vec![u8_t]);
        let g1_th = f_magic;
        let g2a = cp.app_eq(len_c, f_ep)?;
        let g2_th = cp.trans(g2a, len_ep)?;
        let g3a = cp.app_eq(len_c, f_sq)?;
        let g3_th = cp.trans(g3a, len_sq)?;
        let g4a = cp.app_eq(len_c, f_pv)?;
        let g4_th = cp.trans(g4a, len_pv)?;
        let g5a = cp.app_eq(len_c, f_plen_bs)?;
        let g5_th = cp.trans(g5a, len_pl_hdr)?;
        let g6a = cp.app_eq(len_c, f_pl)?;
        let g6b = cp.sym(plen_eq_len_pl)?;
        let g6_th = cp.trans(g6a, g6b)?;
        let g7a = cp.app_eq(len_c, f_dg)?;
        let g7_th = cp.trans(g7a, len_dg)?;
        let ok_th = { let __hb_97 = { let __hb_52 = { let __hb_13 = { let __hb_3 = { let __hb_2 = cp.conj(l, g6_th, g7_th)?; cp.conj(l, g5_th, __hb_2)? }; cp.conj(l, g4_th, __hb_3)? }; cp.conj(l, g3_th, __hb_13)? }; cp.conj(
                l,
                g2_th,__hb_52,
            )? }; cp.conj(
            l,
            g1_th,__hb_97,
        )? };

        let (_, _, pu_rhs) = cp.arena().dest_eq(pu.concl)?;
        let (c_app, else_tm) = crate::logic::dest_app(cp.arena(), pu_rhs)?;
        let (_, then_tm) = crate::logic::dest_app(cp.arena(), c_app)?;
        let cond_eq = cp_cond_of_true(cp, l, opt_p, ok_th, then_tm, else_tm)?;

        // Decode ep, sq, pv, dg back to ve, vs, vp, vd
        let rt8_s = {
            let zt = cp.arena_mut().mk_fvar(0, b8);
            { let __hb_96 = { let __hb_51 = mk_le8_to_bytes(cp.arena_mut(), zt); mk_bytes_to_le8(cp.arena_mut(), __hb_51) }; cp.arena_mut().mk_eq_typed(b8, __hb_96, zt) }
        };
        let le8_u64_s = {
            let zx = cp.arena_mut().mk_fvar(0, u64_t);
            { let __hb_95 = { let __hb_50 = mk_u64_to_le8(cp.arena_mut(), zx); mk_le8_to_u64(cp.arena_mut(), __hb_50) }; cp.arena_mut().mk_eq_typed(u64_t, __hb_95, zx) }
        };
        let ar_d128_s = {
            let zd = cp.arena_mut().mk_fvar(0, d128);
            { let __hb_94 = { let __hb_49 = mk_rep_digest128(cp.arena_mut(), zd); mk_abs_digest128(cp.arena_mut(), __hb_49) }; cp.arena_mut().mk_eq_typed(d128, __hb_94, zd) }
        };
        let b2l8_c = cp.arena_mut().mk_const0(C_BYTES_TO_LE8);
        let l8u_c = cp.arena_mut().mk_const0(crate::bv::C_LE8_TO_U64);
        let abs_d_c = cp.arena_mut().mk_const0(C_ABS_DIGEST128);

        let dec_ep = { let __hb_93 = &[
            { let __hb_48 = cp.app_eq(b2l8_c, f_ep)?; cp.app_eq(l8u_c, __hb_48)? },
            { let __hb_47 = { let __hb_12 = vec![(0, b8, mk_u64_to_le8(cp.arena_mut(), ve))]; cp.use_lemma(le8_bytes_roundtrip, rt8_s, vec![], __hb_12)? }; cp.app_eq(l8u_c, __hb_47)? },
            cp.use_lemma(bv.le8_to_u64_u64_to_le8, le8_u64_s, vec![], vec![(0, u64_t, ve)])?,
        ]; cp.trans_chain(__hb_93)? };
        let dec_sq = { let __hb_92 = &[
            { let __hb_46 = cp.app_eq(b2l8_c, f_sq)?; cp.app_eq(l8u_c, __hb_46)? },
            { let __hb_45 = { let __hb_11 = vec![(0, b8, mk_u64_to_le8(cp.arena_mut(), vs))]; cp.use_lemma(le8_bytes_roundtrip, rt8_s, vec![], __hb_11)? }; cp.app_eq(l8u_c, __hb_45)? },
            cp.use_lemma(bv.le8_to_u64_u64_to_le8, le8_u64_s, vec![], vec![(0, u64_t, vs)])?,
        ]; cp.trans_chain(__hb_92)? };
        let dec_pv = { let __hb_90 = cp.app_eq(abs_d_c, f_pv)?; let __hb_91 = cp.use_lemma(ct.digest128_bij.abs_rep, ar_d128_s, vec![], vec![(0, d128, vp)])?; cp.trans(__hb_90,__hb_91,
        )? };
        let dec_dg = { let __hb_88 = cp.app_eq(abs_d_c, f_dg)?; let __hb_89 = cp.use_lemma(ct.digest128_bij.abs_rep, ar_d128_s, vec![], vec![(0, d128, vd)])?; cp.trans(__hb_88,__hb_89,
        )? };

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
        let c_dig = { let __hb_87 = { let __hb_44 = mk_disk_blk_preimage(a, ep, sq, pv, pl); a.mk_app(vh, __hb_44) }; a.mk_eq_typed(d128, __hb_87, dg) };
        let ok = mk_c_and(a, c_prev, c_dig);
        let out = { let __hb_85 = ty_pair(a, u64_t, bs); let __hb_86 = mk_pair(a, u64_t, bs, sq, pl); mk_pair(a, u64_t, __hb_85, ep, __hb_86) };
        let on_some = { let __hb_84 = { let __hb_42 = mk_some(a, ver_t, out); let __hb_43 = mk_none(a, ver_t); mk_c_cond(a, opt_v, ok, __hb_42, __hb_43) }; mk_lam(a, 3, parsed_t, __hb_84) };
        let body = { let __hb_82 = mk_parse_disk_blk(a, vraw); let __hb_83 = mk_none(a, ver_t); mk_opt_case(a, parsed_t, opt_v, __hb_82, __hb_83, on_some) };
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
        let hyp = { let __hb_81 = cp.arena_mut().mk_const0(C_BV32_MOD); mk_nat_lt(cp.arena_mut(), len_pl, __hb_81) };
        let h_lt = cp.assume(hyp);

        let dig = { let __hb_80 = mk_disk_blk_preimage(cp.arena_mut(), ve, vs, vp, vpl); cp.arena_mut().mk_app(vh, __hb_80) };
        let enc_tm = mk_encode_disk_blk(cp.arena_mut(), vh, ve, vs, vp, vpl);
        let frm_tm = mk_disk_blk_frame(cp.arena_mut(), ve, vs, vp, vpl, dig);
        let raw_enc = mk_append(cp.arena_mut(), u8_t, enc_tm, vpad);
        let raw_frm = mk_append(cp.arena_mut(), u8_t, frm_tm, vpad);

        let ue = { let __hb_79 = cp.arena_mut().mk_eq_typed(bs, enc_tm, frm_tm); cp.ref_thm(encode_disk_blk_unfold, __hb_79) };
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
        let vu_s = { let __hb_78 = mk_verify_disk_blk(cp.arena_mut(), z0, z1, z2); cp.arena_mut().mk_eq_typed(opt_v, __hb_78, unf_body) };
        let vu = cp.use_lemma(verify_disk_blk_unfold, vu_s, vec![], vec![(0, h_ty, vh), (1, d128, vp), (2, bs, raw_frm)])?;
        let (_, _, vu_rhs) = cp.arena().dest_eq(vu.concl)?;
        let (oc_2, on_some) = crate::logic::dest_app(cp.arena(), vu_rhs)?;
        let (_, on_none) = crate::logic::dest_app(cp.arena(), oc_2)?;

        // Apply parse_disk_blk_frame
        let tup = { let __hb_77 = { let __hb_41 = { let __hb_10 = mk_pair(cp.arena_mut(), bs, d128, vpl, dig); mk_pair(cp.arena_mut(), d128, p3_ty, vp, __hb_10) }; mk_pair(
                cp.arena_mut(),
                u64_t,
                p2_ty,
                vs,__hb_41,
            ) }; mk_pair(
            cp.arena_mut(),
            u64_t,
            p1_ty,
            ve,__hb_77,
        ) };
        let pfrm_s = {
            let ze = cp.arena_mut().mk_fvar(0, u64_t);
            let zs = cp.arena_mut().mk_fvar(1, u64_t);
            let zp = cp.arena_mut().mk_fvar(2, d128);
            let zpl = cp.arena_mut().mk_fvar(3, bs);
            let zd = cp.arena_mut().mk_fvar(4, d128);
            let zpad = cp.arena_mut().mk_fvar(5, bs);
            let zh = { let __hb_75 = mk_list_len(cp.arena_mut(), u8_t, zpl); let __hb_76 = cp.arena_mut().mk_const0(C_BV32_MOD); mk_nat_lt(cp.arena_mut(), __hb_75, __hb_76) };
            let zt = { let __hb_74 = { let __hb_40 = { let __hb_9 = mk_pair(cp.arena_mut(), bs, d128, zpl, zd); mk_pair(cp.arena_mut(), d128, p3_ty, zp, __hb_9) }; mk_pair(cp.arena_mut(), u64_t, p2_ty, zs, __hb_40) }; mk_pair(
                cp.arena_mut(),
                u64_t,
                p1_ty,
                ze,__hb_74,
            ) };
            { let __hb_73 = { let __hb_38 = { let __hb_8 = { let __hb_2 = mk_disk_blk_frame(cp.arena_mut(), ze, zs, zp, zpl, zd); mk_append(cp.arena_mut(), u8_t, __hb_2, zpad) }; mk_parse_disk_blk(cp.arena_mut(), __hb_8) }; let __hb_39 = mk_some(cp.arena_mut(), parsed_t, zt); cp.arena_mut().mk_eq_typed(
                    opt_p,__hb_38,__hb_39,
                ) }; mk_c_imp(
                cp.arena_mut(),
                zh,__hb_73,
            ) }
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
        let pr_sq = { let __hb_36 = { let __hb_72 = cp.arena_mut().mk_const(crate::logic::C_FST, vec![u64_t, p2_ty]); cp.app_eq(__hb_72, pr_r1)? }; let __hb_37 = cp.fst_pair(l, u64_t, p2_ty, vs, t2)?; cp.trans(__hb_36, __hb_37)? };
        let pr_r2 = { let __hb_34 = { let __hb_71 = cp.arena_mut().mk_const(crate::logic::C_SND, vec![u64_t, p2_ty]); cp.app_eq(__hb_71, pr_r1)? }; let __hb_35 = cp.snd_pair(l, u64_t, p2_ty, vs, t2)?; cp.trans(__hb_34, __hb_35)? };
        let pr_pv = { let __hb_32 = { let __hb_70 = cp.arena_mut().mk_const(crate::logic::C_FST, vec![d128, p3_ty]); cp.app_eq(__hb_70, pr_r2)? }; let __hb_33 = cp.fst_pair(l, d128, p3_ty, vp, t3)?; cp.trans(__hb_32, __hb_33)? };
        let pr_r3 = { let __hb_30 = { let __hb_69 = cp.arena_mut().mk_const(crate::logic::C_SND, vec![d128, p3_ty]); cp.app_eq(__hb_69, pr_r2)? }; let __hb_31 = cp.snd_pair(l, d128, p3_ty, vp, t3)?; cp.trans(__hb_30, __hb_31)? };
        let pr_pl = { let __hb_28 = { let __hb_68 = cp.arena_mut().mk_const(crate::logic::C_FST, vec![bs, d128]); cp.app_eq(__hb_68, pr_r3)? }; let __hb_29 = cp.fst_pair(l, bs, d128, vpl, dig)?; cp.trans(__hb_28, __hb_29)? };
        let pr_dg = { let __hb_26 = { let __hb_67 = cp.arena_mut().mk_const(crate::logic::C_SND, vec![bs, d128]); cp.app_eq(__hb_67, pr_r3)? }; let __hb_27 = cp.snd_pair(l, bs, d128, vpl, dig)?; cp.trans(__hb_26, __hb_27)? };

        let pre_c = cp.arena_mut().mk_const0(C_DISK_BLK_PREIMAGE);
        let pre_eq = cp.app_many_eq(pre_c, &[pr_ep, pr_sq, pr_pv, pr_pl])?;
        let h_pre_eq = cp.app_eq(vh, pre_eq)?;
        let c_dig_th = { let __hb_66 = cp.sym(pr_dg)?; cp.trans(h_pre_eq, __hb_66)? };
        let ok_th = cp.conj(l, pr_pv, c_dig_th)?;

        let (_, _, s3_rhs) = cp.arena().dest_eq(s3.concl)?;
        let (ca, el) = crate::logic::dest_app(cp.arena(), s3_rhs)?;
        let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
        let s4 = cp_cond_of_true(cp, l, opt_v, ok_th, th, el)?;

        let p_sb = ty_pair(cp.arena_mut(), u64_t, bs);
        let pc_sb = cp.arena_mut().mk_const(C_PAIR, vec![u64_t, bs]);
        let pc_esb = cp.arena_mut().mk_const(C_PAIR, vec![u64_t, p_sb]);
        let some_v = cp.arena_mut().mk_const(crate::godel_switch::C_SOME, vec![ver_t]);
        let s5 = { let __hb_65 = { let __hb_25 = cp.app2_eq(pc_sb, pr_sq, pr_pl)?; cp.app2_eq(pc_esb, pr_ep, __hb_25)? }; cp.app_eq(some_v, __hb_65)? };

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
        let p_eq_st = { let __hb_63 = mk_parse_disk_blk(cp.arena_mut(), vraw); let __hb_64 = mk_some(cp.arena_mut(), parsed_t, vt); cp.arena_mut().mk_eq_typed(opt_p, __hb_63, __hb_64) };
        let c_bad_prev = { let __hb_62 = cp.arena_mut().mk_eq_typed(d128, pv_t, vprev); mk_c_not(cp.arena_mut(), __hb_62) };
        let c_bad_dig = { let __hb_60 = { let __hb_24 = cp.arena_mut().mk_eq_typed(d128, dg_t, h_orig); mk_c_not(cp.arena_mut(), __hb_24) }; let __hb_61 = cp.arena_mut().mk_eq_typed(bs, pre_t, vorig); mk_c_and(
            cp.arena_mut(),__hb_60,__hb_61,
        ) };
        let c_bad_pre = { let __hb_58 = cp.arena_mut().mk_eq_typed(d128, dg_t, h_orig); let __hb_59 = { let __hb_22 = mk_list_mem(cp.arena_mut(), bs, pre_t, vseen); let __hb_23 = { let __hb_7 = cp.arena_mut().mk_eq_typed(bs, pre_t, vorig); mk_c_not(cp.arena_mut(), __hb_7) }; mk_c_and(
                cp.arena_mut(),__hb_22,__hb_23,
            ) }; mk_c_and(
            cp.arena_mut(),__hb_58,__hb_59,
        ) };
        let corrupt_cond = { let __hb_57 = { let __hb_21 = { let __hb_6 = mk_c_or(cp.arena_mut(), c_bad_dig, c_bad_pre); mk_c_or(cp.arena_mut(), c_bad_prev, __hb_6) }; mk_c_imp(cp.arena_mut(), p_eq_st, __hb_21) }; mk_c_forall(
            cp.arena_mut(),
            5,
            parsed_t,__hb_57,
        ) };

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
        let vu_s = { let __hb_56 = mk_verify_disk_blk(cp.arena_mut(), z0, z1, z2); cp.arena_mut().mk_eq_typed(opt_v, __hb_56, unf_body) };
        let vu = cp.use_lemma(verify_disk_blk_unfold, vu_s, vec![], vec![(0, h_ty, vh), (1, d128, vprev), (2, bs, vraw)])?;
        let (_, _, vu_rhs) = cp.arena().dest_eq(vu.concl)?;
        let (oc_2, on_some) = crate::logic::dest_app(cp.arena(), vu_rhs)?;
        let (_, on_none) = crate::logic::dest_app(cp.arena(), oc_2)?;
        let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![parsed_t, opt_v]);

        // Case split on PARSE_DISK_BLK vraw via opt_cases
        let parsed_raw = mk_parse_disk_blk(cp.arena_mut(), vraw);
        let oc_disj = cp_opt_cases(cp, na, parsed_t, parsed_raw)?;
        let h_none_tm = { let __hb_55 = mk_none(cp.arena_mut(), parsed_t); cp.arena_mut().mk_eq_typed(opt_p, parsed_raw, __hb_55) };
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
            let disj3 = { let __hb_54 = cp.forall_elim(l, h_cc, vt)?; cp.mp(l, __hb_54, h_st)? };
            let h_ok = cp.assume(ok_tm);
            let ok_pv = cp.conj_l(l, h_ok)?; // pv_t = vprev
            let ok_dg = cp.conj_r(l, h_ok)?; // h pre_t = dg_t

            let cf_neq_s = {
                let zh = cp.arena_mut().mk_fvar(0, h_ty);
                let zs = cp.arena_mut().mk_fvar(1, seen_ty);
                let zx = cp.arena_mut().mk_fvar(2, bs);
                let zy = cp.arena_mut().mk_fvar(3, bs);
                { let __hb_52 = mk_collision_free_on(cp.arena_mut(), zh, zs); let __hb_53 = { let __hb_19 = mk_list_mem(cp.arena_mut(), bs, zx, zs); let __hb_20 = { let __hb_4 = mk_list_mem(cp.arena_mut(), bs, zy, zs); let __hb_5 = { let __hb_0 = { let __hb_1 = cp.arena_mut().mk_eq_typed(bs, zx, zy); mk_c_not(cp.arena_mut(), __hb_1) }; let __hb_1 = { let __hb_0 = { let __hb_0 = cp.arena_mut().mk_app(zh, zx); let __hb_1 = cp.arena_mut().mk_app(zh, zy); cp.arena_mut().mk_eq_typed(d128, __hb_0, __hb_1) }; mk_c_not(cp.arena_mut(), __hb_0) }; mk_c_imp(
                                cp.arena_mut(),__hb_0,__hb_1,
                            ) }; mk_c_imp(
                            cp.arena_mut(),__hb_4,__hb_5,
                        ) }; mk_c_imp(
                        cp.arena_mut(),__hb_19,__hb_20,
                    ) }; mk_c_imp(
                    cp.arena_mut(),__hb_52,__hb_53,
                ) }
            };

            let b_prev = {
                let h = cp.assume(c_bad_prev);
                let fls = cp.not_elim(l, h, ok_pv)?;
                cp.disch(l, c_bad_prev, fls)?
            };
            let b_dig_pre = {
                let h2 = { let __hb_18 = { let __hb_51 = cp.arena_mut(); mk_c_or(__hb_51, c_bad_dig, c_bad_pre) }; cp.assume(__hb_18) };
                let bd = {
                    let h = cp.assume(c_bad_dig);
                    let neq_d = cp.conj_l(l, h)?;
                    let eq_pre = cp.conj_r(l, h)?;
                    let h_eq = cp.app_eq(vh, eq_pre)?; // h pre_t = h vorig
                    let dg_eq_ho = { let __hb_50 = cp.sym(ok_dg)?; cp.trans(__hb_50, h_eq)? };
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
                { let __hb_49 = mk_c_or(cp.arena_mut(), c_bad_dig, c_bad_pre); cp.disch(l, __hb_49, fls)? }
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
            let tag = { let __hb_48 = mk_nat_numeral(a, 0x10); mk_bv8_of_nat(a, __hb_48) };
            let err = { let __hb_47 = mk_nat_numeral(a, err_code); mk_bv32_of_nat(a, __hb_47) };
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
        let ddir = mk_disk_durable_dir(a, vd);
        let dir_opt = a.mk_app(ddir, key);
        let on_missing = { let __hb_44 = mk_none(a, ver_t); let __hb_45 = { let __hb_17 = a.mk_const0(C_EV_MISSING); mk_disk_log_fault(a, vd, __hb_17) }; mk_pair(a, opt_v, disk, __hb_44, __hb_45) };
        let on_empty = { let __hb_42 = mk_none(a, ver_t); let __hb_43 = { let __hb_16 = a.mk_const0(C_EV_EMPTY); mk_disk_log_fault(a, vd, __hb_16) }; mk_pair(a, opt_v, disk, __hb_42, __hb_43) };
        let on_corrupt = { let __hb_40 = mk_none(a, ver_t); let __hb_41 = { let __hb_15 = a.mk_const0(C_EV_CORRUPT); mk_disk_log_fault(a, vd, __hb_15) }; mk_pair(a, opt_v, disk, __hb_40, __hb_41) };
        let on_val = { let __hb_39 = { let __hb_14 = mk_some(a, ver_t, vv); mk_pair(a, opt_v, disk, __hb_14, vd) }; mk_lam(a, 7, ver_t, __hb_39) };
        let ver_res = { let __hb_38 = mk_sector4k_to_bytes(a, vsec); mk_verify_disk_blk(a, vh, vprev, __hb_38) };
        let on_sec = { let __hb_37 = mk_opt_case(a, ver_t, res_ty, ver_res, on_corrupt, on_val); mk_lam(a, 6, s4k, __hb_37) };
        let sec0_opt = { let dinos = mk_disk_durable_inodes(a, vd); let __hb_35 = a.mk_app(dinos, vino); let __hb_36 = mk_nat_zero(a); mk_list_nth(a, s4k, __hb_35, __hb_36) };
        let on_ino = { let __hb_34 = mk_opt_case(a, s4k, res_ty, sec0_opt, on_empty, on_sec); mk_lam(a, 5, nat, __hb_34) };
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
        let opt_v = { let __hb_33 = ty_verified_blk(a); ty_option(a, __hb_33) };
        let vh = a.mk_fvar(0, h_ty);
        let vprev = a.mk_fvar(1, d128);
        let vd = a.mk_fvar(2, disk);
        let vdir = a.mk_fvar(3, nat);
        let vname = a.mk_fvar(4, bs);
        let body = { let __hb_32 = mk_recovery_load(a, vh, vprev, vd, vdir, vname); mk_fst(a, opt_v, disk, __hb_32) };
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
        let opt_v = { let __hb_31 = ty_verified_blk(a); ty_option(a, __hb_31) };
        let vh = a.mk_fvar(0, h_ty);
        let vprev = a.mk_fvar(1, d128);
        let vd = a.mk_fvar(2, disk);
        let vdir = a.mk_fvar(3, nat);
        let vname = a.mk_fvar(4, bs);
        let body = { let __hb_30 = mk_recovery_load(a, vh, vprev, vd, vdir, vname); mk_snd(a, opt_v, disk, __hb_30) };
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

        let base = { let __hb_29 = { let __hb_12 = mk_nil(a, ver_t); mk_pair(a, lver, disk, __hb_12, vd2) }; mk_lam_many(a, &[(7, d128), (8, u64_t), (9, disk)], __hb_29) };
        let on_torn = { let __hb_27 = mk_nil(a, ver_t); let __hb_28 = { let __hb_11 = a.mk_const0(C_EV_WAL_TORN); mk_disk_log_fault(a, vd2, __hb_11) }; mk_pair(a, lver, disk, __hb_27, __hb_28) };
        let on_seq_bad = { let __hb_25 = mk_nil(a, ver_t); let __hb_26 = { let __hb_10 = a.mk_const0(C_EV_WAL_SEQ); mk_disk_log_fault(a, vd2, __hb_10) }; mk_pair(a, lver, disk, __hb_25, __hb_26) };

        let v_ep = mk_fst(a, u64_t, p_sb, vv);
        let v_r = mk_snd(a, u64_t, p_sb, vv);
        let v_sq = mk_fst(a, u64_t, bs, v_r);
        let v_pl = mk_snd(a, u64_t, bs, v_r);
        let next_p = { let __hb_24 = mk_disk_blk_preimage(a, v_ep, v_sq, vp2, v_pl); a.mk_app(vh, __hb_24) };
        let next_s = { let __hb_23 = mk_bv64_one(a); mk_bv64_add(a, vseq2, __hb_23) };
        let rec_res = mk_app3(a, vrec, next_p, next_s, vd2);
        let on_good = { let __hb_21 = { let __hb_9 = mk_fst(a, lver, disk, rec_res); mk_cons(a, ver_t, vv, __hb_9) }; let __hb_22 = mk_snd(a, lver, disk, rec_res); mk_pair(
            a,
            lver,
            disk,__hb_21,__hb_22,
        ) };
        let on_some = { let __hb_20 = { let __hb_8 = a.mk_eq_typed(u64_t, v_sq, vseq2); mk_c_cond(a, res_ty, __hb_8, on_good, on_seq_bad) }; mk_lam(
            a,
            10,
            ver_t,__hb_20,
        ) };
        let ver_sec = { let __hb_19 = mk_sector4k_to_bytes(a, vsec); mk_verify_disk_blk(a, vh, vp2, __hb_19) };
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
                { let __hb_18 = ty_sector4k(a); ty_list(a, __hb_18) },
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
        let ws_u_s = { let __hb_17 = mk_wal_scan(cp.arena_mut(), vh, vsecs, vp, vseq, vd); cp.arena_mut().mk_eq_typed(res_ty, __hb_17, unf_rhs) };
        let u = cp.use_lemma(wal_scan_unfold, ws_u_s, vec![], vec![(1, ls4k, nil_s)])?;
        let (_, _, u_rhs) = cp.arena().dest_eq(u.concl)?;
        let (a2, _) = crate::logic::dest_app(cp.arena(), u_rhs)?;
        let (a1, _) = crate::logic::dest_app(cp.arena(), a2)?;
        let (fld_tm, _) = crate::logic::dest_app(cp.arena(), a1)?;
        let (f2, _) = crate::logic::dest_app(cp.arena(), fld_tm)?;
        let (f1, step_tm) = crate::logic::dest_app(cp.arena(), f2)?;
        let (_, base_tm) = crate::logic::dest_app(cp.arena(), f1)?;
        let fnil = cp_list_fold_nil(cp, nl, s4k, acc_ty, base_tm, step_tm)?;
        let s1 = { let __hb_2 = { let __hb_6 = { let __hb_16 = cp.refl(vp)?; cp.mk_comb(fnil, __hb_16)? }; let __hb_7 = cp.refl(vseq)?; cp.mk_comb(__hb_6, __hb_7)? }; let __hb_3 = cp.refl(vd)?; cp.mk_comb(__hb_2, __hb_3)? };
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
        let ws_u_s = { let __hb_15 = mk_wal_scan(cp.arena_mut(), vh, vsecs, vp, vseq, vd); cp.arena_mut().mk_eq_typed(res_ty, __hb_15, unf_rhs) };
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
        let s1 = { let __hb_0 = { let __hb_4 = { let __hb_14 = cp.refl(vp)?; cp.mk_comb(fc, __hb_14)? }; let __hb_5 = cp.refl(vseq)?; cp.mk_comb(__hb_4, __hb_5)? }; let __hb_1 = cp.refl(vd)?; cp.mk_comb(__hb_0, __hb_1)? };
        let fld_tl = mk_list_fold(cp.arena_mut(), s4k, acc_ty, base_tm, step_tm, vtl);
        let s2 = cp.beta_reduce_n(step_tm, &[vhd, fld_tl, vp, vseq, vd])?;

        // Rewrite `fld_tl next_p next_s vd` back to `wal_scan vh vtl next_p next_s vd`
        let v_ep = mk_fst(cp.arena_mut(), u64_t, p_sb, vv);
        let v_r = mk_snd(cp.arena_mut(), u64_t, p_sb, vv);
        let v_sq = mk_fst(cp.arena_mut(), u64_t, bs, v_r);
        let v_pl = mk_snd(cp.arena_mut(), u64_t, bs, v_r);
        let next_p = { let __hb_13 = mk_disk_blk_preimage(cp.arena_mut(), v_ep, v_sq, vp, v_pl); cp.arena_mut().mk_app(vh, __hb_13) };
        let next_s = { let __hb_12 = mk_bv64_one(cp.arena_mut()); mk_bv64_add(cp.arena_mut(), vseq, __hb_12) };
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
        let cons_v = { let __hb_11 = cp.arena_mut().mk_const(C_CONS, vec![ver_t]); cp.arena_mut().mk_app(__hb_11, vv) };
        let pair_c = cp.arena_mut().mk_const(C_PAIR, vec![lver, disk]);
        let good_eq = { let __hb_9 = { let __hb_3 = cp.app_eq(fst_c, u_tl_s)?; cp.app_eq(cons_v, __hb_3)? }; let __hb_10 = cp.app_eq(snd_c, u_tl_s)?; cp.app2_eq(pair_c, __hb_9, __hb_10)? };
        let cond_c = cp.arena_mut().mk_const(C_COND, vec![res_ty]);
        let on_seq_bad = { let __hb_7 = mk_nil(cp.arena_mut(), ver_t); let __hb_8 = { let __hb_2 = cp.arena_mut().mk_const0(C_EV_WAL_SEQ); mk_disk_log_fault(cp.arena_mut(), vd, __hb_2) }; mk_pair(cp.arena_mut(), lver, disk, __hb_7, __hb_8) };
        let c_eq = { let __hb_6 = &[{ let __hb_1 = cp.arena_mut().mk_eq_typed(u64_t, v_sq, vseq); cp.refl(__hb_1)? }, good_eq, cp.refl(on_seq_bad)?]; cp.app_many_eq(
            cond_c,__hb_6,
        )? };
        let lam_eq = cp.abs(10, ver_t, c_eq)?;
        let ver_sec = { let __hb_5 = mk_sector4k_to_bytes(cp.arena_mut(), vhd); mk_verify_disk_blk(cp.arena_mut(), vh, vp, __hb_5) };
        let on_torn = { let __hb_3 = mk_nil(cp.arena_mut(), ver_t); let __hb_4 = { let __hb_0 = cp.arena_mut().mk_const0(C_EV_WAL_TORN); mk_disk_log_fault(cp.arena_mut(), vd, __hb_0) }; mk_pair(cp.arena_mut(), lver, disk, __hb_3, __hb_4) };
        let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![ver_t, res_ty]);
        let s3 = { let __hb_2 = &[cp.refl(ver_sec)?, cp.refl(on_torn)?, lam_eq]; cp.app_many_eq(oc_c, __hb_2)? };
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
        let dinos = mk_disk_durable_inodes(a, vd);
        let secs = a.mk_app(dinos, vino);
        let body = { let __hb_0 = mk_bv64_zero(a); mk_wal_scan(a, vh, secs, vprev, __hb_0, vd) };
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

// ============================================================================
// Stage 5: Protocol Definitions, Headline `0x07` Theorems & Negative Controls
// ============================================================================

pub fn mk_atomic_write_d1(a: &mut HolArena, d: TermId, tmp_ino: TermId, new_sec: TermId) -> TermId {
    let c = a.mk_const0(C_ATOMIC_WRITE_D1);
    mk_app3(a, c, d, tmp_ino, new_sec)
}
pub fn mk_atomic_write_d2(a: &mut HolArena, d: TermId, tmp_ino: TermId, new_sec: TermId) -> TermId {
    let c = a.mk_const0(C_ATOMIC_WRITE_D2);
    mk_app3(a, c, d, tmp_ino, new_sec)
}
pub fn mk_atomic_write_d3(
    a: &mut HolArena,
    d: TermId,
    tmp_ino: TermId,
    new_sec: TermId,
    tmp_fd: TermId,
) -> TermId {
    let c = a.mk_const0(C_ATOMIC_WRITE_D3);
    mk_app_many(a, c, &[d, tmp_ino, new_sec, tmp_fd])
}
#[allow(clippy::too_many_arguments)]
pub fn mk_atomic_write_d4(
    a: &mut HolArena,
    d: TermId,
    tmp_ino: TermId,
    new_sec: TermId,
    tmp_fd: TermId,
    dir: TermId,
    tmp_name: TermId,
    target_name: TermId,
) -> TermId {
    let c = a.mk_const0(C_ATOMIC_WRITE_D4);
    mk_app_many(a, c, &[d, tmp_ino, new_sec, tmp_fd, dir, tmp_name, target_name])
}
#[allow(clippy::too_many_arguments)]
pub fn mk_atomic_write_d5(
    a: &mut HolArena,
    d: TermId,
    tmp_ino: TermId,
    new_sec: TermId,
    tmp_fd: TermId,
    dir: TermId,
    tmp_name: TermId,
    target_name: TermId,
) -> TermId {
    let c = a.mk_const0(C_ATOMIC_WRITE_D5);
    mk_app_many(a, c, &[d, tmp_ino, new_sec, tmp_fd, dir, tmp_name, target_name])
}
#[allow(clippy::too_many_arguments)]
pub fn mk_buggy_omit_dir_fsync(
    a: &mut HolArena,
    d: TermId,
    tmp_ino: TermId,
    new_sec: TermId,
    tmp_fd: TermId,
    dir: TermId,
    tmp_name: TermId,
    target_name: TermId,
) -> TermId {
    let c = a.mk_const0(C_BUGGY_OMIT_DIR_FSYNC);
    mk_app_many(a, c, &[d, tmp_ino, new_sec, tmp_fd, dir, tmp_name, target_name])
}
#[allow(clippy::too_many_arguments)]
pub fn mk_buggy_omit_file_fsync(
    a: &mut HolArena,
    d: TermId,
    tmp_ino: TermId,
    new_sec: TermId,
    tmp_fd: TermId,
    dir: TermId,
    tmp_name: TermId,
    target_name: TermId,
) -> TermId {
    let c = a.mk_const0(C_BUGGY_OMIT_FILE_FSYNC);
    mk_app_many(a, c, &[d, tmp_ino, new_sec, tmp_fd, dir, tmp_name, target_name])
}
pub fn mk_buggy_inplace_write(
    a: &mut HolArena,
    d: TermId,
    target_ino: TermId,
    new_sec: TermId,
) -> TermId {
    let c = a.mk_const0(C_BUGGY_INPLACE_WRITE);
    mk_app3(a, c, d, target_ino, new_sec)
}

struct ProtocolDefHashes {
    durable_on_ack_def: Hash,
    durable_on_ack_unfold: Hash,
    atomic_write_inv_def: Hash,
    atomic_write_inv_unfold: Hash,
    atomic_write_d1_def: Hash,
    atomic_write_d1_unfold: Hash,
    atomic_write_d2_def: Hash,
    atomic_write_d2_unfold: Hash,
    atomic_write_d3_def: Hash,
    atomic_write_d3_unfold: Hash,
    atomic_write_d4_def: Hash,
    atomic_write_d4_unfold: Hash,
    atomic_write_d5_def: Hash,
    atomic_write_d5_unfold: Hash,
    buggy_omit_dir_fsync_def: Hash,
    buggy_omit_dir_fsync_unfold: Hash,
    buggy_omit_file_fsync_def: Hash,
    buggy_omit_file_fsync_unfold: Hash,
    buggy_inplace_write_def: Hash,
    buggy_inplace_write_unfold: Hash,
}

fn admit_protocol_defs(core: &mut Core) -> Result<ProtocolDefHashes, CombError> {
    let durable_on_ack_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let d128 = ty_digest128(a);
        let bs = ty_bytes(a);
        let disk = ty_posix_disk(a);
        let sc = ty_crash_sched(a);
        let h_ty = ty_hash_fn(a);
        let ver_t = ty_verified_blk(a);
        let opt_v = ty_option(a, ver_t);
        let vh = a.mk_fvar(0, h_ty);
        let vprev = a.mk_fvar(1, d128);
        let vd = a.mk_fvar(2, disk);
        let vdir = a.mk_fvar(3, nat);
        let vname = a.mk_fvar(4, bs);
        let vexp = a.mk_fvar(5, ver_t);
        let vsc = a.mk_fvar(6, sc);
        let hon = mk_honest_drive(a, vsc);
        let crashed = mk_crash_step(a, vd, vsc);
        let loaded = mk_recovery_load_val(a, vh, vprev, crashed, vdir, vname);
        let some_exp = mk_some(a, ver_t, vexp);
        let eq = a.mk_eq_typed(opt_v, loaded, some_exp);
        let imp = mk_c_imp(a, hon, eq);
        let body = mk_c_forall(a, 6, sc, imp);
        Ok(mk_lam_many(
            a,
            &[(0, h_ty), (1, d128), (2, disk), (3, nat), (4, bs), (5, ver_t)],
            body,
        ))
    };
    let durable_on_ack_def = admit_def_const_safe(
        core,
        C_DURABLE_ON_ACK,
        0,
        register_posix_disk_sigs,
        durable_on_ack_rhs,
    )?;
    let durable_on_ack_unfold = admit_unfold_safe(
        core,
        C_DURABLE_ON_ACK,
        0,
        durable_on_ack_def,
        |a| {
            vec![
                ty_hash_fn(a),
                ty_digest128(a),
                ty_posix_disk(a),
                ty_nat(a),
                ty_bytes(a),
                ty_verified_blk(a),
            ]
        },
        register_posix_disk_sigs,
        durable_on_ack_rhs,
    )?;

    let atomic_write_inv_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let d128 = ty_digest128(a);
        let bs = ty_bytes(a);
        let disk = ty_posix_disk(a);
        let sc = ty_crash_sched(a);
        let h_ty = ty_hash_fn(a);
        let ver_t = ty_verified_blk(a);
        let opt_v = ty_option(a, ver_t);
        let vh = a.mk_fvar(0, h_ty);
        let vprev = a.mk_fvar(1, d128);
        let vd = a.mk_fvar(2, disk);
        let vdir = a.mk_fvar(3, nat);
        let vname = a.mk_fvar(4, bs);
        let vold = a.mk_fvar(5, ver_t);
        let vnew = a.mk_fvar(6, ver_t);
        let vsc = a.mk_fvar(7, sc);
        let hon = mk_honest_drive(a, vsc);
        let crashed = mk_crash_step(a, vd, vsc);
        let loaded = mk_recovery_load_val(a, vh, vprev, crashed, vdir, vname);
        let some_old = mk_some(a, ver_t, vold);
        let some_new = mk_some(a, ver_t, vnew);
        let eq1 = a.mk_eq_typed(opt_v, loaded, some_old);
        let eq2 = a.mk_eq_typed(opt_v, loaded, some_new);
        let disj = mk_c_or(a, eq1, eq2);
        let imp = mk_c_imp(a, hon, disj);
        let body = mk_c_forall(a, 7, sc, imp);
        Ok(mk_lam_many(
            a,
            &[
                (0, h_ty),
                (1, d128),
                (2, disk),
                (3, nat),
                (4, bs),
                (5, ver_t),
                (6, ver_t),
            ],
            body,
        ))
    };
    let atomic_write_inv_def = admit_def_const_safe(
        core,
        C_ATOMIC_WRITE_INV,
        0,
        register_posix_disk_sigs,
        atomic_write_inv_rhs,
    )?;
    let atomic_write_inv_unfold = admit_unfold_safe(
        core,
        C_ATOMIC_WRITE_INV,
        0,
        atomic_write_inv_def,
        |a| {
            vec![
                ty_hash_fn(a),
                ty_digest128(a),
                ty_posix_disk(a),
                ty_nat(a),
                ty_bytes(a),
                ty_verified_blk(a),
                ty_verified_blk(a),
            ]
        },
        register_posix_disk_sigs,
        atomic_write_inv_rhs,
    )?;

    let aw_d1_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let s4k = ty_sector4k(a);
        let disk = ty_posix_disk(a);
        let vd = a.mk_fvar(0, disk);
        let vino = a.mk_fvar(1, nat);
        let vsec = a.mk_fvar(2, s4k);
        let nz = mk_nat_zero(a);
        let body = mk_disk_write_sector(a, vd, vino, nz, vsec);
        Ok(mk_lam_many(a, &[(0, disk), (1, nat), (2, s4k)], body))
    };
    let atomic_write_d1_def =
        admit_def_const_safe(core, C_ATOMIC_WRITE_D1, 0, register_posix_disk_sigs, aw_d1_rhs)?;
    let atomic_write_d1_unfold = admit_unfold_safe(
        core,
        C_ATOMIC_WRITE_D1,
        0,
        atomic_write_d1_def,
        |a| vec![ty_posix_disk(a), ty_nat(a), ty_sector4k(a)],
        register_posix_disk_sigs,
        aw_d1_rhs,
    )?;

    let aw_d2_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let s4k = ty_sector4k(a);
        let disk = ty_posix_disk(a);
        let vd = a.mk_fvar(0, disk);
        let vino = a.mk_fvar(1, nat);
        let vsec = a.mk_fvar(2, s4k);
        let d1 = mk_atomic_write_d1(a, vd, vino, vsec);
        let body = mk_disk_fsync_file(a, d1, vino);
        Ok(mk_lam_many(a, &[(0, disk), (1, nat), (2, s4k)], body))
    };
    let atomic_write_d2_def =
        admit_def_const_safe(core, C_ATOMIC_WRITE_D2, 0, register_posix_disk_sigs, aw_d2_rhs)?;
    let atomic_write_d2_unfold = admit_unfold_safe(
        core,
        C_ATOMIC_WRITE_D2,
        0,
        atomic_write_d2_def,
        |a| vec![ty_posix_disk(a), ty_nat(a), ty_sector4k(a)],
        register_posix_disk_sigs,
        aw_d2_rhs,
    )?;

    let aw_d3_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let u32_t = ty_bv32(a);
        let s4k = ty_sector4k(a);
        let disk = ty_posix_disk(a);
        let vd = a.mk_fvar(0, disk);
        let vino = a.mk_fvar(1, nat);
        let vsec = a.mk_fvar(2, s4k);
        let vfd = a.mk_fvar(3, u32_t);
        let d2 = mk_atomic_write_d2(a, vd, vino, vsec);
        let body = mk_disk_close_fd(a, d2, vfd);
        Ok(mk_lam_many(a, &[(0, disk), (1, nat), (2, s4k), (3, u32_t)], body))
    };
    let atomic_write_d3_def =
        admit_def_const_safe(core, C_ATOMIC_WRITE_D3, 0, register_posix_disk_sigs, aw_d3_rhs)?;
    let atomic_write_d3_unfold = admit_unfold_safe(
        core,
        C_ATOMIC_WRITE_D3,
        0,
        atomic_write_d3_def,
        |a| vec![ty_posix_disk(a), ty_nat(a), ty_sector4k(a), ty_bv32(a)],
        register_posix_disk_sigs,
        aw_d3_rhs,
    )?;

    let aw_d4_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let u32_t = ty_bv32(a);
        let bs = ty_bytes(a);
        let s4k = ty_sector4k(a);
        let disk = ty_posix_disk(a);
        let vd = a.mk_fvar(0, disk);
        let vino = a.mk_fvar(1, nat);
        let vsec = a.mk_fvar(2, s4k);
        let vfd = a.mk_fvar(3, u32_t);
        let vdir = a.mk_fvar(4, nat);
        let vtmp = a.mk_fvar(5, bs);
        let vtar = a.mk_fvar(6, bs);
        let d3 = mk_atomic_write_d3(a, vd, vino, vsec, vfd);
        let body = mk_disk_rename(a, d3, vdir, vtmp, vdir, vtar);
        Ok(mk_lam_many(
            a,
            &[
                (0, disk),
                (1, nat),
                (2, s4k),
                (3, u32_t),
                (4, nat),
                (5, bs),
                (6, bs),
            ],
            body,
        ))
    };
    let atomic_write_d4_def =
        admit_def_const_safe(core, C_ATOMIC_WRITE_D4, 0, register_posix_disk_sigs, aw_d4_rhs)?;
    let atomic_write_d4_unfold = admit_unfold_safe(
        core,
        C_ATOMIC_WRITE_D4,
        0,
        atomic_write_d4_def,
        |a| {
            vec![
                ty_posix_disk(a),
                ty_nat(a),
                ty_sector4k(a),
                ty_bv32(a),
                ty_nat(a),
                ty_bytes(a),
                ty_bytes(a),
            ]
        },
        register_posix_disk_sigs,
        aw_d4_rhs,
    )?;

    let aw_d5_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let u32_t = ty_bv32(a);
        let bs = ty_bytes(a);
        let s4k = ty_sector4k(a);
        let disk = ty_posix_disk(a);
        let vd = a.mk_fvar(0, disk);
        let vino = a.mk_fvar(1, nat);
        let vsec = a.mk_fvar(2, s4k);
        let vfd = a.mk_fvar(3, u32_t);
        let vdir = a.mk_fvar(4, nat);
        let vtmp = a.mk_fvar(5, bs);
        let vtar = a.mk_fvar(6, bs);
        let d4 = mk_atomic_write_d4(a, vd, vino, vsec, vfd, vdir, vtmp, vtar);
        let body = mk_disk_fsync_dir(a, d4, vdir);
        Ok(mk_lam_many(
            a,
            &[
                (0, disk),
                (1, nat),
                (2, s4k),
                (3, u32_t),
                (4, nat),
                (5, bs),
                (6, bs),
            ],
            body,
        ))
    };
    let atomic_write_d5_def =
        admit_def_const_safe(core, C_ATOMIC_WRITE_D5, 0, register_posix_disk_sigs, aw_d5_rhs)?;
    let atomic_write_d5_unfold = admit_unfold_safe(
        core,
        C_ATOMIC_WRITE_D5,
        0,
        atomic_write_d5_def,
        |a| {
            vec![
                ty_posix_disk(a),
                ty_nat(a),
                ty_sector4k(a),
                ty_bv32(a),
                ty_nat(a),
                ty_bytes(a),
                ty_bytes(a),
            ]
        },
        register_posix_disk_sigs,
        aw_d5_rhs,
    )?;

    let buggy_omit_dir_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let u32_t = ty_bv32(a);
        let bs = ty_bytes(a);
        let s4k = ty_sector4k(a);
        let disk = ty_posix_disk(a);
        let vd = a.mk_fvar(0, disk);
        let vino = a.mk_fvar(1, nat);
        let vsec = a.mk_fvar(2, s4k);
        let vfd = a.mk_fvar(3, u32_t);
        let vdir = a.mk_fvar(4, nat);
        let vtmp = a.mk_fvar(5, bs);
        let vtar = a.mk_fvar(6, bs);
        let body = mk_atomic_write_d4(a, vd, vino, vsec, vfd, vdir, vtmp, vtar);
        Ok(mk_lam_many(
            a,
            &[
                (0, disk),
                (1, nat),
                (2, s4k),
                (3, u32_t),
                (4, nat),
                (5, bs),
                (6, bs),
            ],
            body,
        ))
    };
    let buggy_omit_dir_fsync_def = admit_def_const_safe(
        core,
        C_BUGGY_OMIT_DIR_FSYNC,
        0,
        register_posix_disk_sigs,
        buggy_omit_dir_rhs,
    )?;
    let buggy_omit_dir_fsync_unfold = admit_unfold_safe(
        core,
        C_BUGGY_OMIT_DIR_FSYNC,
        0,
        buggy_omit_dir_fsync_def,
        |a| {
            vec![
                ty_posix_disk(a),
                ty_nat(a),
                ty_sector4k(a),
                ty_bv32(a),
                ty_nat(a),
                ty_bytes(a),
                ty_bytes(a),
            ]
        },
        register_posix_disk_sigs,
        buggy_omit_dir_rhs,
    )?;

    let buggy_omit_file_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let u32_t = ty_bv32(a);
        let bs = ty_bytes(a);
        let s4k = ty_sector4k(a);
        let disk = ty_posix_disk(a);
        let vd = a.mk_fvar(0, disk);
        let vino = a.mk_fvar(1, nat);
        let vsec = a.mk_fvar(2, s4k);
        let vfd = a.mk_fvar(3, u32_t);
        let vdir = a.mk_fvar(4, nat);
        let vtmp = a.mk_fvar(5, bs);
        let vtar = a.mk_fvar(6, bs);
        let d1 = mk_atomic_write_d1(a, vd, vino, vsec);
        let d_cl = mk_disk_close_fd(a, d1, vfd);
        let d_rn = mk_disk_rename(a, d_cl, vdir, vtmp, vdir, vtar);
        let body = mk_disk_fsync_dir(a, d_rn, vdir);
        Ok(mk_lam_many(
            a,
            &[
                (0, disk),
                (1, nat),
                (2, s4k),
                (3, u32_t),
                (4, nat),
                (5, bs),
                (6, bs),
            ],
            body,
        ))
    };
    let buggy_omit_file_fsync_def = admit_def_const_safe(
        core,
        C_BUGGY_OMIT_FILE_FSYNC,
        0,
        register_posix_disk_sigs,
        buggy_omit_file_rhs,
    )?;
    let buggy_omit_file_fsync_unfold = admit_unfold_safe(
        core,
        C_BUGGY_OMIT_FILE_FSYNC,
        0,
        buggy_omit_file_fsync_def,
        |a| {
            vec![
                ty_posix_disk(a),
                ty_nat(a),
                ty_sector4k(a),
                ty_bv32(a),
                ty_nat(a),
                ty_bytes(a),
                ty_bytes(a),
            ]
        },
        register_posix_disk_sigs,
        buggy_omit_file_rhs,
    )?;

    let buggy_inplace_rhs = |a: &mut HolArena| -> Result<TermId, CombError> {
        let nat = ty_nat(a);
        let s4k = ty_sector4k(a);
        let disk = ty_posix_disk(a);
        let vd = a.mk_fvar(0, disk);
        let vino = a.mk_fvar(1, nat);
        let vsec = a.mk_fvar(2, s4k);
        let nz = mk_nat_zero(a);
        let body = mk_disk_write_sector(a, vd, vino, nz, vsec);
        Ok(mk_lam_many(a, &[(0, disk), (1, nat), (2, s4k)], body))
    };
    let buggy_inplace_write_def = admit_def_const_safe(
        core,
        C_BUGGY_INPLACE_WRITE,
        0,
        register_posix_disk_sigs,
        buggy_inplace_rhs,
    )?;
    let buggy_inplace_write_unfold = admit_unfold_safe(
        core,
        C_BUGGY_INPLACE_WRITE,
        0,
        buggy_inplace_write_def,
        |a| vec![ty_posix_disk(a), ty_nat(a), ty_sector4k(a)],
        register_posix_disk_sigs,
        buggy_inplace_rhs,
    )?;

    Ok(ProtocolDefHashes {
        durable_on_ack_def,
        durable_on_ack_unfold,
        atomic_write_inv_def,
        atomic_write_inv_unfold,
        atomic_write_d1_def,
        atomic_write_d1_unfold,
        atomic_write_d2_def,
        atomic_write_d2_unfold,
        atomic_write_d3_def,
        atomic_write_d3_unfold,
        atomic_write_d4_def,
        atomic_write_d4_unfold,
        atomic_write_d5_def,
        atomic_write_d5_unfold,
        buggy_omit_dir_fsync_def,
        buggy_omit_dir_fsync_unfold,
        buggy_omit_file_fsync_def,
        buggy_omit_file_fsync_unfold,
        buggy_inplace_write_def,
        buggy_inplace_write_unfold,
    })
}

/// Evaluate `RECOVERY_LOAD h prev d dir name` when `durable_dir d (dir, name) = SOME ino`,
/// `LIST_NTH (durable_inodes d ino) 0 = SOME sec`, and `VERIFY_DISK_BLK h prev (SECTOR4K_TO_BYTES sec) = SOME val`,
/// returning `⊢ RECOVERY_LOAD_VAL h prev d dir name = SOME val`.
#[allow(clippy::too_many_arguments)]
fn cp_recovery_load_val_some(
    cp: &mut CombProof<'_>,
    bv: &BvTheoryHashes,
    fr: &FramingHashes,
    h: TermId,
    prev: TermId,
    d: TermId,
    dir: TermId,
    name: TermId,
    ino: TermId,
    sec: TermId,
    val: TermId,
    dir_eq: Step,
    sec_eq: Step,
    ver_eq: Step,
) -> Result<Step, CombError> {
    let na = &bv.pc.na;
    let l = &na.nl.logic;
    let nat = ty_nat(cp.arena_mut());
    let d128 = ty_digest128(cp.arena_mut());
    let bs = ty_bytes(cp.arena_mut());
    let s4k = ty_sector4k(cp.arena_mut());
    let disk = ty_posix_disk(cp.arena_mut());
    let h_ty = ty_hash_fn(cp.arena_mut());
    let ver_t = ty_verified_blk(cp.arena_mut());
    let opt_v = ty_option(cp.arena_mut(), ver_t);
    let res_ty = ty_pair(cp.arena_mut(), opt_v, disk);

    // Unfold RECOVERY_LOAD_VAL h prev d dir name = FST (RECOVERY_LOAD h prev d dir name)
    let rlv_s = {
        let a = cp.arena_mut();
        let zh = a.mk_fvar(0, h_ty);
        let zp = a.mk_fvar(1, d128);
        let zd = a.mk_fvar(2, disk);
        let zdir = a.mk_fvar(3, nat);
        let zn = a.mk_fvar(4, bs);
        let lhs = mk_recovery_load_val(a, zh, zp, zd, zdir, zn);
        let rl = mk_recovery_load(a, zh, zp, zd, zdir, zn);
        let rhs = mk_fst(a, opt_v, disk, rl);
        a.mk_eq_typed(opt_v, lhs, rhs)
    };
    let u_val = cp.use_lemma(
        fr.recovery_load_val_unfold,
        rlv_s,
        vec![],
        vec![(0, h_ty, h), (1, d128, prev), (2, disk, d), (3, nat, dir), (4, bs, name)],
    )?;

    // Unfold RECOVERY_LOAD h prev d dir name
    let rl_s = {
        let a = cp.arena_mut();
        let zh = a.mk_fvar(0, h_ty);
        let zp = a.mk_fvar(1, d128);
        let zd = a.mk_fvar(2, disk);
        let zdir = a.mk_fvar(3, nat);
        let zn = a.mk_fvar(4, bs);
        let zino = a.mk_fvar(5, nat);
        let zsec = a.mk_fvar(6, s4k);
        let zv = a.mk_fvar(7, ver_t);
        let key = mk_pair(a, nat, bs, zdir, zn);
        let ddir = mk_disk_durable_dir(a, zd);
        let dir_opt = a.mk_app(ddir, key);
        let on_missing = {
            let n0 = mk_none(a, ver_t);
            let ev = a.mk_const0(C_EV_MISSING);
            let lf = mk_disk_log_fault(a, zd, ev);
            mk_pair(a, opt_v, disk, n0, lf)
        };
        let on_empty = {
            let n0 = mk_none(a, ver_t);
            let ev = a.mk_const0(C_EV_EMPTY);
            let lf = mk_disk_log_fault(a, zd, ev);
            mk_pair(a, opt_v, disk, n0, lf)
        };
        let on_corrupt = {
            let n0 = mk_none(a, ver_t);
            let ev = a.mk_const0(C_EV_CORRUPT);
            let lf = mk_disk_log_fault(a, zd, ev);
            mk_pair(a, opt_v, disk, n0, lf)
        };
        let on_val = {
            let sv = mk_some(a, ver_t, zv);
            let pr = mk_pair(a, opt_v, disk, sv, zd);
            mk_lam(a, 7, ver_t, pr)
        };
        let ver_res = {
            let s4b = mk_sector4k_to_bytes(a, zsec);
            mk_verify_disk_blk(a, zh, zp, s4b)
        };
        let on_sec = {
            let oc = mk_opt_case(a, ver_t, res_ty, ver_res, on_corrupt, on_val);
            mk_lam(a, 6, s4k, oc)
        };
        let sec0_opt = {
            let dinos = mk_disk_durable_inodes(a, zd);
            let lst = a.mk_app(dinos, zino);
            let nz = mk_nat_zero(a);
            mk_list_nth(a, s4k, lst, nz)
        };
        let on_ino = {
            let oc = mk_opt_case(a, s4k, res_ty, sec0_opt, on_empty, on_sec);
            mk_lam(a, 5, nat, oc)
        };
        let rhs = mk_opt_case(a, nat, res_ty, dir_opt, on_missing, on_ino);
        let lhs = mk_recovery_load(a, zh, zp, zd, zdir, zn);
        a.mk_eq_typed(res_ty, lhs, rhs)
    };
    let u_rl = cp.use_lemma(
        fr.recovery_load_unfold,
        rl_s,
        vec![],
        vec![(0, h_ty, h), (1, d128, prev), (2, disk, d), (3, nat, dir), (4, bs, name)],
    )?;
    let (_, _, rl_rhs) = cp.arena().dest_eq(u_rl.concl)?;
    let (oc1_2, on_ino) = crate::logic::dest_app(cp.arena(), rl_rhs)?;
    let (_, on_missing) = crate::logic::dest_app(cp.arena(), oc1_2)?;
    let oc1_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![nat, res_ty]);
    let r_om = cp.refl(on_missing)?;
    let r_oi = cp.refl(on_ino)?;
    let s1 = cp.app_many_eq(oc1_c, &[dir_eq, r_om, r_oi])?;
    let s2 = cp_opt_case_some(cp, na, nat, res_ty, ino, on_missing, on_ino)?;
    let s3 = cp.beta(on_ino, ino)?;

    let (_, _, s3_rhs) = cp.arena().dest_eq(s3.concl)?;
    let (oc2_2, on_sec) = crate::logic::dest_app(cp.arena(), s3_rhs)?;
    let (_, on_empty) = crate::logic::dest_app(cp.arena(), oc2_2)?;
    let oc2_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![s4k, res_ty]);
    let r_oe = cp.refl(on_empty)?;
    let r_os = cp.refl(on_sec)?;
    let s4 = cp.app_many_eq(oc2_c, &[sec_eq, r_oe, r_os])?;
    let s5 = cp_opt_case_some(cp, na, s4k, res_ty, sec, on_empty, on_sec)?;
    let s6 = cp.beta(on_sec, sec)?;

    let (_, _, s6_rhs) = cp.arena().dest_eq(s6.concl)?;
    let (oc3_2, on_val) = crate::logic::dest_app(cp.arena(), s6_rhs)?;
    let (_, on_corrupt) = crate::logic::dest_app(cp.arena(), oc3_2)?;
    let oc3_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![ver_t, res_ty]);
    let r_oc = cp.refl(on_corrupt)?;
    let r_ov = cp.refl(on_val)?;
    let s7 = cp.app_many_eq(oc3_c, &[ver_eq, r_oc, r_ov])?;
    let s8 = cp_opt_case_some(cp, na, ver_t, res_ty, val, on_corrupt, on_val)?;
    let s9 = cp.beta(on_val, val)?;

    let rl_eq = cp.trans_chain(&[u_rl, s1, s2, s3, s4, s5, s6, s7, s8, s9])?;
    let fst_c = cp.arena_mut().mk_const(crate::logic::C_FST, vec![opt_v, disk]);
    let f1 = cp.app_eq(fst_c, rl_eq)?;
    let some_v = mk_some(cp.arena_mut(), ver_t, val);
    let f2 = cp.fst_pair(l, opt_v, disk, some_v, d)?;
    cp.trans_chain(&[u_val, f1, f2])
}

/// Evaluate `RECOVERY_LOAD h prev d dir name` when `durable_dir d (dir, name) = SOME ino`,
/// `LIST_NTH (durable_inodes d ino) 0 = SOME sec`, and `VERIFY_DISK_BLK h prev (SECTOR4K_TO_BYTES sec) = NONE`,
/// returning `⊢ RECOVERY_LOAD h prev d dir name = (NONE, DISK_LOG_FAULT d EV_CORRUPT)`.
#[allow(clippy::too_many_arguments)]
fn cp_recovery_load_corrupt(
    cp: &mut CombProof<'_>,
    bv: &BvTheoryHashes,
    fr: &FramingHashes,
    h: TermId,
    prev: TermId,
    d: TermId,
    dir: TermId,
    name: TermId,
    ino: TermId,
    sec: TermId,
    dir_eq: Step,
    sec_eq: Step,
    ver_none_eq: Step,
) -> Result<Step, CombError> {
    let na = &bv.pc.na;
    let nat = ty_nat(cp.arena_mut());
    let d128 = ty_digest128(cp.arena_mut());
    let bs = ty_bytes(cp.arena_mut());
    let s4k = ty_sector4k(cp.arena_mut());
    let disk = ty_posix_disk(cp.arena_mut());
    let h_ty = ty_hash_fn(cp.arena_mut());
    let ver_t = ty_verified_blk(cp.arena_mut());
    let opt_v = ty_option(cp.arena_mut(), ver_t);
    let res_ty = ty_pair(cp.arena_mut(), opt_v, disk);

    let rl_s = {
        let a = cp.arena_mut();
        let zh = a.mk_fvar(0, h_ty);
        let zp = a.mk_fvar(1, d128);
        let zd = a.mk_fvar(2, disk);
        let zdir = a.mk_fvar(3, nat);
        let zn = a.mk_fvar(4, bs);
        let zino = a.mk_fvar(5, nat);
        let zsec = a.mk_fvar(6, s4k);
        let zv = a.mk_fvar(7, ver_t);
        let key = mk_pair(a, nat, bs, zdir, zn);
        let ddir = mk_disk_durable_dir(a, zd);
        let dir_opt = a.mk_app(ddir, key);
        let on_missing = {
            let n0 = mk_none(a, ver_t);
            let ev = a.mk_const0(C_EV_MISSING);
            let lf = mk_disk_log_fault(a, zd, ev);
            mk_pair(a, opt_v, disk, n0, lf)
        };
        let on_empty = {
            let n0 = mk_none(a, ver_t);
            let ev = a.mk_const0(C_EV_EMPTY);
            let lf = mk_disk_log_fault(a, zd, ev);
            mk_pair(a, opt_v, disk, n0, lf)
        };
        let on_corrupt = {
            let n0 = mk_none(a, ver_t);
            let ev = a.mk_const0(C_EV_CORRUPT);
            let lf = mk_disk_log_fault(a, zd, ev);
            mk_pair(a, opt_v, disk, n0, lf)
        };
        let on_val = {
            let sv = mk_some(a, ver_t, zv);
            let pr = mk_pair(a, opt_v, disk, sv, zd);
            mk_lam(a, 7, ver_t, pr)
        };
        let ver_res = {
            let s4b = mk_sector4k_to_bytes(a, zsec);
            mk_verify_disk_blk(a, zh, zp, s4b)
        };
        let on_sec = {
            let oc = mk_opt_case(a, ver_t, res_ty, ver_res, on_corrupt, on_val);
            mk_lam(a, 6, s4k, oc)
        };
        let sec0_opt = {
            let dinos = mk_disk_durable_inodes(a, zd);
            let lst = a.mk_app(dinos, zino);
            let nz = mk_nat_zero(a);
            mk_list_nth(a, s4k, lst, nz)
        };
        let on_ino = {
            let oc = mk_opt_case(a, s4k, res_ty, sec0_opt, on_empty, on_sec);
            mk_lam(a, 5, nat, oc)
        };
        let rhs = mk_opt_case(a, nat, res_ty, dir_opt, on_missing, on_ino);
        let lhs = mk_recovery_load(a, zh, zp, zd, zdir, zn);
        a.mk_eq_typed(res_ty, lhs, rhs)
    };
    let u_rl = cp.use_lemma(
        fr.recovery_load_unfold,
        rl_s,
        vec![],
        vec![(0, h_ty, h), (1, d128, prev), (2, disk, d), (3, nat, dir), (4, bs, name)],
    )?;
    let (_, _, rl_rhs) = cp.arena().dest_eq(u_rl.concl)?;
    let (oc1_2, on_ino) = crate::logic::dest_app(cp.arena(), rl_rhs)?;
    let (_, on_missing) = crate::logic::dest_app(cp.arena(), oc1_2)?;
    let oc1_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![nat, res_ty]);
    let r_om = cp.refl(on_missing)?;
    let r_oi = cp.refl(on_ino)?;
    let s1 = cp.app_many_eq(oc1_c, &[dir_eq, r_om, r_oi])?;
    let s2 = cp_opt_case_some(cp, na, nat, res_ty, ino, on_missing, on_ino)?;
    let s3 = cp.beta(on_ino, ino)?;

    let (_, _, s3_rhs) = cp.arena().dest_eq(s3.concl)?;
    let (oc2_2, on_sec) = crate::logic::dest_app(cp.arena(), s3_rhs)?;
    let (_, on_empty) = crate::logic::dest_app(cp.arena(), oc2_2)?;
    let oc2_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![s4k, res_ty]);
    let r_oe = cp.refl(on_empty)?;
    let r_os = cp.refl(on_sec)?;
    let s4 = cp.app_many_eq(oc2_c, &[sec_eq, r_oe, r_os])?;
    let s5 = cp_opt_case_some(cp, na, s4k, res_ty, sec, on_empty, on_sec)?;
    let s6 = cp.beta(on_sec, sec)?;

    let (_, _, s6_rhs) = cp.arena().dest_eq(s6.concl)?;
    let (oc3_2, on_val) = crate::logic::dest_app(cp.arena(), s6_rhs)?;
    let (_, on_corrupt) = crate::logic::dest_app(cp.arena(), oc3_2)?;
    let oc3_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![ver_t, res_ty]);
    let r_oc = cp.refl(on_corrupt)?;
    let r_ov = cp.refl(on_val)?;
    let s7 = cp.app_many_eq(oc3_c, &[ver_none_eq, r_oc, r_ov])?;
    let s8 = cp_opt_case_none(cp, na, ver_t, res_ty, on_corrupt, on_val)?;
    cp.trans_chain(&[u_rl, s1, s2, s3, s4, s5, s6, s7, s8])
}

/// Evaluate `RECOVERY_LOAD_VAL h prev d dir name` when `durable_dir d (dir, name) = SOME ino`
/// and `LIST_NTH (durable_inodes d ino) 0 = NONE`, returning `⊢ RECOVERY_LOAD_VAL ... = NONE`.
#[allow(clippy::too_many_arguments)]
fn cp_recovery_load_val_empty(
    cp: &mut CombProof<'_>,
    bv: &BvTheoryHashes,
    fr: &FramingHashes,
    h: TermId,
    prev: TermId,
    d: TermId,
    dir: TermId,
    name: TermId,
    ino: TermId,
    dir_eq: Step,
    sec_none_eq: Step,
) -> Result<Step, CombError> {
    let na = &bv.pc.na;
    let l = &na.nl.logic;
    let nat = ty_nat(cp.arena_mut());
    let d128 = ty_digest128(cp.arena_mut());
    let bs = ty_bytes(cp.arena_mut());
    let s4k = ty_sector4k(cp.arena_mut());
    let disk = ty_posix_disk(cp.arena_mut());
    let h_ty = ty_hash_fn(cp.arena_mut());
    let ver_t = ty_verified_blk(cp.arena_mut());
    let opt_v = ty_option(cp.arena_mut(), ver_t);
    let res_ty = ty_pair(cp.arena_mut(), opt_v, disk);

    let rlv_s = {
        let a = cp.arena_mut();
        let zh = a.mk_fvar(0, h_ty);
        let zp = a.mk_fvar(1, d128);
        let zd = a.mk_fvar(2, disk);
        let zdir = a.mk_fvar(3, nat);
        let zn = a.mk_fvar(4, bs);
        let lhs = mk_recovery_load_val(a, zh, zp, zd, zdir, zn);
        let rl = mk_recovery_load(a, zh, zp, zd, zdir, zn);
        let rhs = mk_fst(a, opt_v, disk, rl);
        a.mk_eq_typed(opt_v, lhs, rhs)
    };
    let u_val = cp.use_lemma(
        fr.recovery_load_val_unfold,
        rlv_s,
        vec![],
        vec![(0, h_ty, h), (1, d128, prev), (2, disk, d), (3, nat, dir), (4, bs, name)],
    )?;
    let rl_s = {
        let a = cp.arena_mut();
        let zh = a.mk_fvar(0, h_ty);
        let zp = a.mk_fvar(1, d128);
        let zd = a.mk_fvar(2, disk);
        let zdir = a.mk_fvar(3, nat);
        let zn = a.mk_fvar(4, bs);
        let zino = a.mk_fvar(5, nat);
        let zsec = a.mk_fvar(6, s4k);
        let zv = a.mk_fvar(7, ver_t);
        let key = mk_pair(a, nat, bs, zdir, zn);
        let ddir = mk_disk_durable_dir(a, zd);
        let dir_opt = a.mk_app(ddir, key);
        let on_missing = {
            let n0 = mk_none(a, ver_t);
            let ev = a.mk_const0(C_EV_MISSING);
            let lf = mk_disk_log_fault(a, zd, ev);
            mk_pair(a, opt_v, disk, n0, lf)
        };
        let on_empty = {
            let n0 = mk_none(a, ver_t);
            let ev = a.mk_const0(C_EV_EMPTY);
            let lf = mk_disk_log_fault(a, zd, ev);
            mk_pair(a, opt_v, disk, n0, lf)
        };
        let on_corrupt = {
            let n0 = mk_none(a, ver_t);
            let ev = a.mk_const0(C_EV_CORRUPT);
            let lf = mk_disk_log_fault(a, zd, ev);
            mk_pair(a, opt_v, disk, n0, lf)
        };
        let on_val = {
            let sv = mk_some(a, ver_t, zv);
            let pr = mk_pair(a, opt_v, disk, sv, zd);
            mk_lam(a, 7, ver_t, pr)
        };
        let ver_res = {
            let s4b = mk_sector4k_to_bytes(a, zsec);
            mk_verify_disk_blk(a, zh, zp, s4b)
        };
        let on_sec = {
            let oc = mk_opt_case(a, ver_t, res_ty, ver_res, on_corrupt, on_val);
            mk_lam(a, 6, s4k, oc)
        };
        let sec0_opt = {
            let dinos = mk_disk_durable_inodes(a, zd);
            let lst = a.mk_app(dinos, zino);
            let nz = mk_nat_zero(a);
            mk_list_nth(a, s4k, lst, nz)
        };
        let on_ino = {
            let oc = mk_opt_case(a, s4k, res_ty, sec0_opt, on_empty, on_sec);
            mk_lam(a, 5, nat, oc)
        };
        let rhs = mk_opt_case(a, nat, res_ty, dir_opt, on_missing, on_ino);
        let lhs = mk_recovery_load(a, zh, zp, zd, zdir, zn);
        a.mk_eq_typed(res_ty, lhs, rhs)
    };
    let u_rl = cp.use_lemma(
        fr.recovery_load_unfold,
        rl_s,
        vec![],
        vec![(0, h_ty, h), (1, d128, prev), (2, disk, d), (3, nat, dir), (4, bs, name)],
    )?;
    let (_, _, rl_rhs) = cp.arena().dest_eq(u_rl.concl)?;
    let (oc1_2, on_ino) = crate::logic::dest_app(cp.arena(), rl_rhs)?;
    let (_, on_missing) = crate::logic::dest_app(cp.arena(), oc1_2)?;
    let oc1_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![nat, res_ty]);
    let r_om = cp.refl(on_missing)?;
    let r_oi = cp.refl(on_ino)?;
    let s1 = cp.app_many_eq(oc1_c, &[dir_eq, r_om, r_oi])?;
    let s2 = cp_opt_case_some(cp, na, nat, res_ty, ino, on_missing, on_ino)?;
    let s3 = cp.beta(on_ino, ino)?;

    let (_, _, s3_rhs) = cp.arena().dest_eq(s3.concl)?;
    let (oc2_2, on_sec) = crate::logic::dest_app(cp.arena(), s3_rhs)?;
    let (_, on_empty) = crate::logic::dest_app(cp.arena(), oc2_2)?;
    let oc2_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![s4k, res_ty]);
    let r_oe = cp.refl(on_empty)?;
    let r_os = cp.refl(on_sec)?;
    let s4 = cp.app_many_eq(oc2_c, &[sec_none_eq, r_oe, r_os])?;
    let s5 = cp_opt_case_none(cp, na, s4k, res_ty, on_empty, on_sec)?;
    let rl_eq = cp.trans_chain(&[u_rl, s1, s2, s3, s4, s5])?;
    let fst_c = cp.arena_mut().mk_const(crate::logic::C_FST, vec![opt_v, disk]);
    let f1 = cp.app_eq(fst_c, rl_eq)?;
    let none_v = mk_none(cp.arena_mut(), ver_t);
    let ev_empty = cp.arena_mut().mk_const0(C_EV_EMPTY);
    let lf = mk_disk_log_fault(cp.arena_mut(), d, ev_empty);
    let f2 = cp.fst_pair(l, opt_v, disk, none_v, lf)?;
    cp.trans_chain(&[u_val, f1, f2])
}

/// Helper: derive `⊢ ∀ w. LIST_MEM w [] ==> ¬(FST w = ino)` (vacuously clean dirty_writes).
fn cp_clean_inode_of_nil_dw(
    cp: &mut CombProof<'_>,
    bv: &BvTheoryHashes,
    lc: &ListCombHashes,
    d: TermId,
    ino: TermId,
    dw_nil_eq: Step,
) -> Result<Step, CombError> {
    let l = &bv.pc.na.nl.logic;
    let b = cp.arena().ty_bool();
    let nat = ty_nat(cp.arena_mut());
    let s4k = ty_sector4k(cp.arena_mut());
    let p_ns = ty_pair(cp.arena_mut(), nat, s4k);
    let dw = ty_dirty_write(cp.arena_mut());
    let vw = cp.arena_mut().mk_fvar(81, dw);
    let dw_d = mk_disk_dirty_writes(cp.arena_mut(), d);
    let hyp = mk_list_mem(cp.arena_mut(), dw, vw, dw_d);
    let h = cp.assume(hyp);
    let mem_c = cp.arena_mut().mk_const(C_LIST_MEM, vec![dw]);
    let mem_w = cp.arena_mut().mk_app(mem_c, vw);
    let s1 = cp.app_eq(mem_w, dw_nil_eq)?;
    let mn_s = {
        let a = cp.arena_mut();
        let tv0 = a.ty_var(0);
        let zx = a.mk_fvar(0, tv0);
        let n0 = mk_nil(a, tv0);
        let lhs = mk_list_mem(a, tv0, zx, n0);
        let cf = mk_c_false(a);
        a.mk_eq_typed(b, lhs, cf)
    };
    let s2 = cp.use_lemma(lc.list_mem_nil, mn_s, vec![(0, dw)], vec![(0, dw, vw)])?;
    let eq_f = cp.trans(s1, s2)?;
    let fls = cp.eq_mp(eq_f, h)?;
    let goal = {
        let a = cp.arena_mut();
        let f = mk_fst(a, nat, p_ns, vw);
        let eq = a.mk_eq_typed(nat, f, ino);
        mk_c_not(a, eq)
    };
    let res = cp.false_elim(l, fls, goal)?;
    let imp = cp.disch(l, hyp, res)?;
    cp.forall_intro(l, 81, dw, imp)
}

/// Helper: derive `⊢ ∀ e. LIST_MEM e [] ==> ¬(ekey e = k)` (vacuously clean dirty_dirs).
fn cp_clean_dir_of_nil_dd(
    cp: &mut CombProof<'_>,
    bv: &BvTheoryHashes,
    lc: &ListCombHashes,
    d: TermId,
    k: TermId,
    dd_nil_eq: Step,
) -> Result<Step, CombError> {
    let l = &bv.pc.na.nl.logic;
    let b = cp.arena().ty_bool();
    let nat = ty_nat(cp.arena_mut());
    let bs = ty_bytes(cp.arena_mut());
    let opt_ino = ty_option(cp.arena_mut(), nat);
    let dk = ty_dir_key(cp.arena_mut());
    let p_bo = ty_pair(cp.arena_mut(), bs, opt_ino);
    let dd = ty_dirty_dir(cp.arena_mut());
    let ve = cp.arena_mut().mk_fvar(82, dd);
    let dd_d = mk_disk_dirty_dirs(cp.arena_mut(), d);
    let hyp = mk_list_mem(cp.arena_mut(), dd, ve, dd_d);
    let h = cp.assume(hyp);
    let mem_c = cp.arena_mut().mk_const(C_LIST_MEM, vec![dd]);
    let mem_e = cp.arena_mut().mk_app(mem_c, ve);
    let s1 = cp.app_eq(mem_e, dd_nil_eq)?;
    let mn_s = {
        let a = cp.arena_mut();
        let tv0 = a.ty_var(0);
        let zx = a.mk_fvar(0, tv0);
        let n0 = mk_nil(a, tv0);
        let lhs = mk_list_mem(a, tv0, zx, n0);
        let cf = mk_c_false(a);
        a.mk_eq_typed(b, lhs, cf)
    };
    let s2 = cp.use_lemma(lc.list_mem_nil, mn_s, vec![(0, dd)], vec![(0, dd, ve)])?;
    let eq_f = cp.trans(s1, s2)?;
    let fls = cp.eq_mp(eq_f, h)?;
    let goal = {
        let a = cp.arena_mut();
        let d0 = mk_fst(a, nat, p_bo, ve);
        let r0 = mk_snd(a, nat, p_bo, ve);
        let n0 = mk_fst(a, bs, opt_ino, r0);
        let ek = mk_pair(a, nat, bs, d0, n0);
        let eq = a.mk_eq_typed(dk, ek, k);
        mk_c_not(a, eq)
    };
    let res = cp.false_elim(l, fls, goal)?;
    let imp = cp.disch(l, hyp, res)?;
    cp.forall_intro(l, 82, dd, imp)
}

/// Helper: instantiate `crash_step_honest_preserves_clean_inode` on `(d, sched, ino)`.
#[allow(clippy::too_many_arguments)]
fn cp_crash_preserves_clean_inode(
    cp: &mut CombProof<'_>,
    bv: &BvTheoryHashes,
    tr: &TransitionsHashes,
    d: TermId,
    sched: TermId,
    ino: TermId,
    hon_th: Step,
    clean_th: Step,
) -> Result<Step, CombError> {
    let l = &bv.pc.na.nl.logic;
    let nat = ty_nat(cp.arena_mut());
    let s4k = ty_sector4k(cp.arena_mut());
    let ls4k = ty_list(cp.arena_mut(), s4k);
    let p_ns = ty_pair(cp.arena_mut(), nat, s4k);
    let disk = ty_posix_disk(cp.arena_mut());
    let sc = ty_crash_sched(cp.arena_mut());
    let dw = ty_dirty_write(cp.arena_mut());
    let schema = {
        let a = cp.arena_mut();
        let zd = a.mk_fvar(0, disk);
        let zs = a.mk_fvar(1, sc);
        let zino = a.mk_fvar(2, nat);
        let zw = a.mk_fvar(3, dw);
        let h_hon = mk_honest_drive(a, zs);
        let dw_zd = mk_disk_dirty_writes(a, zd);
        let m = mk_list_mem(a, dw, zw, dw_zd);
        let f = mk_fst(a, nat, p_ns, zw);
        let eq_i = a.mk_eq_typed(nat, f, zino);
        let neq_i = mk_c_not(a, eq_i);
        let imp_w = mk_c_imp(a, m, neq_i);
        let h_cln = mk_c_forall(a, 3, dw, imp_w);
        let cs = mk_crash_step(a, zd, zs);
        let di_cs = mk_disk_durable_inodes(a, cs);
        let lhs = a.mk_app(di_cs, zino);
        let di_zd = mk_disk_durable_inodes(a, zd);
        let rhs = a.mk_app(di_zd, zino);
        let eq = a.mk_eq_typed(ls4k, lhs, rhs);
        let i2 = mk_c_imp(a, h_cln, eq);
        mk_c_imp(a, h_hon, i2)
    };
    let th = cp.use_lemma(
        tr.crash_step_honest_preserves_clean_inode,
        schema,
        vec![],
        vec![(0, disk, d), (1, sc, sched), (2, nat, ino)],
    )?;
    let th1 = cp.mp(l, th, hon_th)?;
    cp.mp(l, th1, clean_th)
}

/// Helper: instantiate `crash_step_honest_preserves_clean_dir` on `(d, sched, k)`.
fn cp_crash_preserves_clean_dir(
    cp: &mut CombProof<'_>,
    bv: &BvTheoryHashes,
    tr: &TransitionsHashes,
    d: TermId,
    sched: TermId,
    k: TermId,
    clean_th: Step,
) -> Result<Step, CombError> {
    let l = &bv.pc.na.nl.logic;
    let nat = ty_nat(cp.arena_mut());
    let bs = ty_bytes(cp.arena_mut());
    let opt_ino = ty_option(cp.arena_mut(), nat);
    let dk = ty_dir_key(cp.arena_mut());
    let p_bo = ty_pair(cp.arena_mut(), bs, opt_ino);
    let disk = ty_posix_disk(cp.arena_mut());
    let sc = ty_crash_sched(cp.arena_mut());
    let dd = ty_dirty_dir(cp.arena_mut());
    let schema = {
        let a = cp.arena_mut();
        let zd = a.mk_fvar(0, disk);
        let zs = a.mk_fvar(1, sc);
        let zk = a.mk_fvar(2, dk);
        let ze = a.mk_fvar(4, dd);
        let dd_zd = mk_disk_dirty_dirs(a, zd);
        let m = mk_list_mem(a, dd, ze, dd_zd);
        let d0 = mk_fst(a, nat, p_bo, ze);
        let r0 = mk_snd(a, nat, p_bo, ze);
        let n0 = mk_fst(a, bs, opt_ino, r0);
        let ek = mk_pair(a, nat, bs, d0, n0);
        let eq_k = a.mk_eq_typed(dk, ek, zk);
        let neq_k = mk_c_not(a, eq_k);
        let imp_e = mk_c_imp(a, m, neq_k);
        let h_cln = mk_c_forall(a, 4, dd, imp_e);
        let cs = mk_crash_step(a, zd, zs);
        let ddir_cs = mk_disk_durable_dir(a, cs);
        let lhs = a.mk_app(ddir_cs, zk);
        let ddir_zd = mk_disk_durable_dir(a, zd);
        let rhs = a.mk_app(ddir_zd, zk);
        let eq = a.mk_eq_typed(opt_ino, lhs, rhs);
        mk_c_imp(a, h_cln, eq)
    };
    let th = cp.use_lemma(
        tr.crash_step_honest_preserves_clean_dir,
        schema,
        vec![],
        vec![(0, disk, d), (1, sc, sched), (2, dk, k)],
    )?;
    cp.mp(l, th, clean_th)
}

/// Helper: project field `idx` (`0..8`) of `DISK_WRITE_SECTOR d ino sec val`.
#[allow(clippy::too_many_arguments)]
fn cp_disk_write_proj(
    cp: &mut CombProof<'_>,
    ct: &CoreTypesHashes,
    tr: &TransitionsHashes,
    d: TermId,
    ino: TermId,
    sec: TermId,
    val: TermId,
    field_idx: usize,
    proj_cid: u32,
) -> Result<Step, CombError> {
    let nat = ty_nat(cp.arena_mut());
    let s4k = ty_sector4k(cp.arena_mut());
    let disk = ty_posix_disk(cp.arena_mut());
    let dw = ty_dirty_write(cp.arena_mut());
    let p_ns = ty_pair(cp.arena_mut(), nat, s4k);
    let build_vals = |a: &mut HolArena, d0: TermId, i0: TermId, s0: TermId, v0: TermId| -> [TermId; 8] {
        let p_sv = mk_pair(a, nat, s4k, s0, v0);
        let entry = mk_pair(a, nat, p_ns, i0, p_sv);
        let inos = mk_disk_inodes(a, d0);
        let inodes_new = mk_inode_map_set(a, inos, entry);
        let n0 = mk_nil(a, dw);
        let single = mk_cons(a, dw, entry, n0);
        let dw0 = mk_disk_dirty_writes(a, d0);
        let dw_new = mk_append(a, dw, dw0, single);
        [
            inodes_new,
            mk_disk_durable_inodes(a, d0),
            dw_new,
            mk_disk_dir_entries(a, d0),
            mk_disk_durable_dir(a, d0),
            mk_disk_dirty_dirs(a, d0),
            mk_disk_open_fds(a, d0),
            mk_disk_fault_log(a, d0),
        ]
    };
    let unf_s = {
        let a = cp.arena_mut();
        let zd = a.mk_fvar(0, disk);
        let zi = a.mk_fvar(1, nat);
        let zs = a.mk_fvar(2, nat);
        let zv = a.mk_fvar(3, s4k);
        let vs = build_vals(a, zd, zi, zs, zv);
        let rhs = mk_posix_disk(a, vs[0], vs[1], vs[2], vs[3], vs[4], vs[5], vs[6], vs[7]);
        let lhs = mk_disk_write_sector(a, zd, zi, zs, zv);
        a.mk_eq_typed(disk, lhs, rhs)
    };
    let u = cp.use_lemma(
        tr.disk_write_sector_unfold,
        unf_s,
        vec![],
        vec![(0, disk, d), (1, nat, ino), (2, nat, sec), (3, s4k, val)],
    )?;
    let pc = cp.arena_mut().mk_const0(proj_cid);
    let s1 = cp.app_eq(pc, u)?;
    let vals = build_vals(cp.arena_mut(), d, ino, sec, val);
    let ftys = disk_field_tys(cp.arena_mut());
    let s2 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, field_idx, C_MK_POSIX_DISK, proj_cid, &ftys, &vals)?;
    cp.trans(s1, s2)
}

/// Helper: project field `idx` (`0..8`) of `DISK_FSYNC_FILE d ino`.
fn cp_disk_fsync_file_proj(
    cp: &mut CombProof<'_>,
    ct: &CoreTypesHashes,
    tr: &TransitionsHashes,
    d: TermId,
    ino: TermId,
    field_idx: usize,
    proj_cid: u32,
) -> Result<Step, CombError> {
    let nat = ty_nat(cp.arena_mut());
    let s4k = ty_sector4k(cp.arena_mut());
    let p_ns = ty_pair(cp.arena_mut(), nat, s4k);
    let disk = ty_posix_disk(cp.arena_mut());
    let dw = ty_dirty_write(cp.arena_mut());
    let build_vals = |a: &mut HolArena, d0: TermId, i0: TermId| -> [TermId; 8] {
        let vw = a.mk_fvar(2, dw);
        let f = mk_fst(a, nat, p_ns, vw);
        let eq = a.mk_eq_typed(nat, f, i0);
        let is_ino = mk_lam(a, 2, dw, eq);
        let neq = mk_c_not(a, eq);
        let not_ino = mk_lam(a, 2, dw, neq);
        let dw_cur = mk_disk_dirty_writes(a, d0);
        let to_commit = mk_list_filter(a, dw, is_ino, dw_cur);
        let remaining = mk_list_filter(a, dw, not_ino, dw_cur);
        let di = mk_disk_durable_inodes(a, d0);
        let dur_new = mk_apply_write_list(a, di, to_commit);
        [
            mk_disk_inodes(a, d0),
            dur_new,
            remaining,
            mk_disk_dir_entries(a, d0),
            mk_disk_durable_dir(a, d0),
            mk_disk_dirty_dirs(a, d0),
            mk_disk_open_fds(a, d0),
            mk_disk_fault_log(a, d0),
        ]
    };
    let unf_s = {
        let a = cp.arena_mut();
        let zd = a.mk_fvar(0, disk);
        let zi = a.mk_fvar(1, nat);
        let vs = build_vals(a, zd, zi);
        let rhs = mk_posix_disk(a, vs[0], vs[1], vs[2], vs[3], vs[4], vs[5], vs[6], vs[7]);
        let lhs = mk_disk_fsync_file(a, zd, zi);
        a.mk_eq_typed(disk, lhs, rhs)
    };
    let u = cp.use_lemma(
        tr.disk_fsync_file_unfold,
        unf_s,
        vec![],
        vec![(0, disk, d), (1, nat, ino)],
    )?;
    let pc = cp.arena_mut().mk_const0(proj_cid);
    let s1 = cp.app_eq(pc, u)?;
    let vals = build_vals(cp.arena_mut(), d, ino);
    let ftys = disk_field_tys(cp.arena_mut());
    let s2 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, field_idx, C_MK_POSIX_DISK, proj_cid, &ftys, &vals)?;
    cp.trans(s1, s2)
}

/// Helper: project field `idx` (`0..8`) of `DISK_CLOSE_FD d fd`.
fn cp_disk_close_fd_proj(
    cp: &mut CombProof<'_>,
    ct: &CoreTypesHashes,
    tr: &TransitionsHashes,
    d: TermId,
    fd: TermId,
    field_idx: usize,
    proj_cid: u32,
) -> Result<Step, CombError> {
    let u32_t = ty_bv32(cp.arena_mut());
    let fdt = ty_fd_target(cp.arena_mut());
    let ofdt = ty_option(cp.arena_mut(), fdt);
    let disk = ty_posix_disk(cp.arena_mut());
    let build_vals = |a: &mut HolArena, d0: TermId, fd0: TermId| -> [TermId; 8] {
        let vf2 = a.mk_fvar(2, u32_t);
        let eq = a.mk_eq_typed(u32_t, vf2, fd0);
        let n0 = mk_none(a, fdt);
        let fds0 = mk_disk_open_fds(a, d0);
        let app = a.mk_app(fds0, vf2);
        let cnd = mk_c_cond(a, ofdt, eq, n0, app);
        let fds_new = mk_lam(a, 2, u32_t, cnd);
        [
            mk_disk_inodes(a, d0),
            mk_disk_durable_inodes(a, d0),
            mk_disk_dirty_writes(a, d0),
            mk_disk_dir_entries(a, d0),
            mk_disk_durable_dir(a, d0),
            mk_disk_dirty_dirs(a, d0),
            fds_new,
            mk_disk_fault_log(a, d0),
        ]
    };
    let unf_s = {
        let a = cp.arena_mut();
        let zd = a.mk_fvar(0, disk);
        let zfd = a.mk_fvar(1, u32_t);
        let vs = build_vals(a, zd, zfd);
        let rhs = mk_posix_disk(a, vs[0], vs[1], vs[2], vs[3], vs[4], vs[5], vs[6], vs[7]);
        let lhs = mk_disk_close_fd(a, zd, zfd);
        a.mk_eq_typed(disk, lhs, rhs)
    };
    let u = cp.use_lemma(
        tr.disk_close_fd_unfold,
        unf_s,
        vec![],
        vec![(0, disk, d), (1, u32_t, fd)],
    )?;
    let pc = cp.arena_mut().mk_const0(proj_cid);
    let s1 = cp.app_eq(pc, u)?;
    let vals = build_vals(cp.arena_mut(), d, fd);
    let ftys = disk_field_tys(cp.arena_mut());
    let s2 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, field_idx, C_MK_POSIX_DISK, proj_cid, &ftys, &vals)?;
    cp.trans(s1, s2)
}

/// Helper: project field `idx` (`0..8`) of `DISK_RENAME d od on nd nn`.
#[allow(clippy::too_many_arguments)]
fn cp_disk_rename_proj(
    cp: &mut CombProof<'_>,
    ct: &CoreTypesHashes,
    tr: &TransitionsHashes,
    d: TermId,
    od: TermId,
    on: TermId,
    nd: TermId,
    nn: TermId,
    field_idx: usize,
    proj_cid: u32,
) -> Result<Step, CombError> {
    let nat = ty_nat(cp.arena_mut());
    let bs = ty_bytes(cp.arena_mut());
    let opt_ino = ty_option(cp.arena_mut(), nat);
    let dk = ty_dir_key(cp.arena_mut());
    let dd = ty_dirty_dir(cp.arena_mut());
    let p_bo = ty_pair(cp.arena_mut(), bs, opt_ino);
    let disk = ty_posix_disk(cp.arena_mut());
    let build_vals = |a: &mut HolArena, d0: TermId, od0: TermId, on0: TermId, nd0: TermId, nn0: TermId| -> [TermId; 8] {
        let vk = a.mk_fvar(5, dk);
        let ok = mk_pair(a, nat, bs, od0, on0);
        let nk = mk_pair(a, nat, bs, nd0, nn0);
        let de = mk_disk_dir_entries(a, d0);
        let src = a.mk_app(de, ok);
        let eq_nk = a.mk_eq_typed(dk, vk, nk);
        let eq_ok = a.mk_eq_typed(dk, vk, ok);
        let n_ino = mk_none(a, nat);
        let de_vk = a.mk_app(de, vk);
        let c2 = mk_c_cond(a, opt_ino, eq_ok, n_ino, de_vk);
        let c1 = mk_c_cond(a, opt_ino, eq_nk, src, c2);
        let de_new = mk_lam(a, 5, dk, c1);
        let p_new = mk_pair(a, bs, opt_ino, nn0, src);
        let e_new = mk_pair(a, nat, p_bo, nd0, p_new);
        let p_old = mk_pair(a, bs, opt_ino, on0, n_ino);
        let e_old = mk_pair(a, nat, p_bo, od0, p_old);
        let nil_dd = mk_nil(a, dd);
        let c_old = mk_cons(a, dd, e_old, nil_dd);
        let two = mk_cons(a, dd, e_new, c_old);
        let dd0 = mk_disk_dirty_dirs(a, d0);
        let dd_new = mk_append(a, dd, dd0, two);
        [
            mk_disk_inodes(a, d0),
            mk_disk_durable_inodes(a, d0),
            mk_disk_dirty_writes(a, d0),
            de_new,
            mk_disk_durable_dir(a, d0),
            dd_new,
            mk_disk_open_fds(a, d0),
            mk_disk_fault_log(a, d0),
        ]
    };
    let unf_s = {
        let a = cp.arena_mut();
        let zd = a.mk_fvar(0, disk);
        let zod = a.mk_fvar(1, nat);
        let zon = a.mk_fvar(2, bs);
        let znd = a.mk_fvar(3, nat);
        let znn = a.mk_fvar(4, bs);
        let vs = build_vals(a, zd, zod, zon, znd, znn);
        let rhs = mk_posix_disk(a, vs[0], vs[1], vs[2], vs[3], vs[4], vs[5], vs[6], vs[7]);
        let lhs = mk_disk_rename(a, zd, zod, zon, znd, znn);
        a.mk_eq_typed(disk, lhs, rhs)
    };
    let u = cp.use_lemma(
        tr.disk_rename_unfold,
        unf_s,
        vec![],
        vec![(0, disk, d), (1, nat, od), (2, bs, on), (3, nat, nd), (4, bs, nn)],
    )?;
    let pc = cp.arena_mut().mk_const0(proj_cid);
    let s1 = cp.app_eq(pc, u)?;
    let vals = build_vals(cp.arena_mut(), d, od, on, nd, nn);
    let ftys = disk_field_tys(cp.arena_mut());
    let s2 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, field_idx, C_MK_POSIX_DISK, proj_cid, &ftys, &vals)?;
    cp.trans(s1, s2)
}

/// Helper: project field `idx` (`0..8`) of `DISK_FSYNC_DIR d dir`.
fn cp_disk_fsync_dir_proj(
    cp: &mut CombProof<'_>,
    ct: &CoreTypesHashes,
    tr: &TransitionsHashes,
    d: TermId,
    dir: TermId,
    field_idx: usize,
    proj_cid: u32,
) -> Result<Step, CombError> {
    let nat = ty_nat(cp.arena_mut());
    let bs = ty_bytes(cp.arena_mut());
    let opt_ino = ty_option(cp.arena_mut(), nat);
    let p_bo = ty_pair(cp.arena_mut(), bs, opt_ino);
    let dd = ty_dirty_dir(cp.arena_mut());
    let disk = ty_posix_disk(cp.arena_mut());
    let build_vals = |a: &mut HolArena, d0: TermId, dir0: TermId| -> [TermId; 8] {
        let ve = a.mk_fvar(2, dd);
        let f = mk_fst(a, nat, p_bo, ve);
        let eq = a.mk_eq_typed(nat, f, dir0);
        let is_dir = mk_lam(a, 2, dd, eq);
        let neq = mk_c_not(a, eq);
        let not_dir = mk_lam(a, 2, dd, neq);
        let dd_cur = mk_disk_dirty_dirs(a, d0);
        let to_commit = mk_list_filter(a, dd, is_dir, dd_cur);
        let remaining = mk_list_filter(a, dd, not_dir, dd_cur);
        let ddir = mk_disk_durable_dir(a, d0);
        let dur_new = mk_apply_dir_list(a, ddir, to_commit);
        [
            mk_disk_inodes(a, d0),
            mk_disk_durable_inodes(a, d0),
            mk_disk_dirty_writes(a, d0),
            mk_disk_dir_entries(a, d0),
            dur_new,
            remaining,
            mk_disk_open_fds(a, d0),
            mk_disk_fault_log(a, d0),
        ]
    };
    let unf_s = {
        let a = cp.arena_mut();
        let zd = a.mk_fvar(0, disk);
        let zdir = a.mk_fvar(1, nat);
        let vs = build_vals(a, zd, zdir);
        let rhs = mk_posix_disk(a, vs[0], vs[1], vs[2], vs[3], vs[4], vs[5], vs[6], vs[7]);
        let lhs = mk_disk_fsync_dir(a, zd, zdir);
        a.mk_eq_typed(disk, lhs, rhs)
    };
    let u = cp.use_lemma(
        tr.disk_fsync_dir_unfold,
        unf_s,
        vec![],
        vec![(0, disk, d), (1, nat, dir)],
    )?;
    let pc = cp.arena_mut().mk_const0(proj_cid);
    let s1 = cp.app_eq(pc, u)?;
    let vals = build_vals(cp.arena_mut(), d, dir);
    let ftys = disk_field_tys(cp.arena_mut());
    let s2 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, field_idx, C_MK_POSIX_DISK, proj_cid, &ftys, &vals)?;
    cp.trans(s1, s2)
}

/// Helper: simplify `LIST_FILTER p (CONS h t)` using `list_filter_cons` + `list_filter_nil`.
fn cp_filter_cons(
    cp: &mut CombProof<'_>,
    lc: &ListCombHashes,
    elem_ty: TypeId,
    p: TermId,
    h: TermId,
    t: TermId,
) -> Result<Step, CombError> {
    let b = cp.arena().ty_bool();
    let l0 = ty_list(cp.arena_mut(), elem_ty);
    let pty = cp.arena_mut().ty_fun(elem_ty, b);
    let fc_s = {
        let a = cp.arena_mut();
        let tv0 = a.ty_var(0);
        let lt0 = ty_list(a, tv0);
        let pt0 = a.ty_fun(tv0, b);
        let zp = a.mk_fvar(0, pt0);
        let zh = a.mk_fvar(2, tv0);
        let zt = a.mk_fvar(3, lt0);
        let cht = mk_cons(a, tv0, zh, zt);
        let lhs = mk_list_filter(a, tv0, zp, cht);
        let ph = a.mk_app(zp, zh);
        let ft = mk_list_filter(a, tv0, zp, zt);
        let cft = mk_cons(a, tv0, zh, ft);
        let rhs = mk_c_cond(a, lt0, ph, cft, ft);
        a.mk_eq_typed(lt0, lhs, rhs)
    };
    cp.use_lemma(
        lc.list_filter_cons,
        fc_s,
        vec![(0, elem_ty)],
        vec![(0, pty, p), (2, elem_ty, h), (3, l0, t)],
    )
}

fn cp_filter_nil(
    cp: &mut CombProof<'_>,
    lc: &ListCombHashes,
    elem_ty: TypeId,
    p: TermId,
) -> Result<Step, CombError> {
    let b = cp.arena().ty_bool();
    let pty = cp.arena_mut().ty_fun(elem_ty, b);
    let fn_s = {
        let a = cp.arena_mut();
        let tv0 = a.ty_var(0);
        let lt0 = ty_list(a, tv0);
        let pt0 = a.ty_fun(tv0, b);
        let zp = a.mk_fvar(0, pt0);
        let n0 = mk_nil(a, tv0);
        let lhs = mk_list_filter(a, tv0, zp, n0);
        a.mk_eq_typed(lt0, lhs, n0)
    };
    cp.use_lemma(lc.list_filter_nil, fn_s, vec![(0, elem_ty)], vec![(0, pty, p)])
}

fn disk_field_tys(a: &mut HolArena) -> [TypeId; 8] {
    let imap = ty_inode_map(a);
    let dw = ty_dirty_write(a);
    let dmap = ty_dir_map(a);
    let dd = ty_dirty_dir(a);
    let fdmap = ty_fd_map(a);
    let fe = ty_fail_event(a);
    [
        imap,
        imap,
        ty_list(a, dw),
        dmap,
        dmap,
        ty_list(a, dd),
        fdmap,
        ty_list(a, fe),
    ]
}

/// O(log n) binary-numeral addition: `⊢ mk_nat_numeral(a) + mk_nat_numeral(b) = mk_nat_numeral(a + b)`.
fn cp_prove_nat_add_numeral(
    cp: &mut CombProof<'_>,
    na: &NatArithHashes,
    a_val: u128,
    b_val: u128,
) -> Result<Step, CombError> {
    let a_tm = mk_nat_numeral(cp.arena_mut(), a_val);
    let b_tm = mk_nat_numeral(cp.arena_mut(), b_val);
    if a_val == 0 {
        return Ok(cp.nat_add_zero_l(na, b_tm));
    }
    if b_val == 0 {
        return Ok(cp.nat_add_zero_r(na, a_tm));
    }
    let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
    let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);

    let ah = a_val / 2;
    let bh = b_val / 2;
    let a_odd = (a_val & 1) == 1;
    let b_odd = (b_val & 1) == 1;
    let ah_tm = mk_nat_numeral(cp.arena_mut(), ah);
    let bh_tm = mk_nat_numeral(cp.arena_mut(), bh);
    let a_even = mk_nat_add(cp.arena_mut(), ah_tm, ah_tm);
    let b_even = mk_nat_add(cp.arena_mut(), bh_tm, bh_tm);

    let a_unf = if a_odd {
        cp.nat_bit1_unfold(na, ah_tm)
    } else {
        cp.nat_bit0_unfold(na, ah_tm)
    };
    let b_unf = if b_odd {
        cp.nat_bit1_unfold(na, bh_tm)
    } else {
        cp.nat_bit0_unfold(na, bh_tm)
    };
    let init_eq = cp.app2_eq(add_c, a_unf, b_unf)?;

    // Strip leading SUC from odd a and/or odd b:
    let strip_eq = match (a_odd, b_odd) {
        (false, false) => init_eq,
        (true, false) => {
            let s = cp.nat_add_suc_l(na, a_even, b_even);
            cp.trans(init_eq, s)?
        }
        (false, true) => {
            let s = cp.nat_add_suc_r(na, a_even, b_even);
            cp.trans(init_eq, s)?
        }
        (true, true) => {
            let s_b = mk_nat_suc(cp.arena_mut(), b_even);
            let s1 = cp.nat_add_suc_l(na, a_even, s_b);
            let sr = cp.nat_add_suc_r(na, a_even, b_even);
            let s2 = cp.app_eq(suc_c, sr)?;
            cp.trans_chain(&[init_eq, s1, s2])?
        }
    };

    // (ah + ah) + (bh + bh) = (ah + bh) + (ah + bh) = c + c
    let c_val = ah + bh;
    let c_tm = mk_nat_numeral(cp.arena_mut(), c_val);
    let ab = mk_nat_add(cp.arena_mut(), ah_tm, bh_tm);
    let r1 = cp.nat_add_assoc(na, ah_tm, ah_tm, b_even);
    let r2 = {
        let ra = cp.refl(ah_tm)?;
        let ass = cp.nat_add_assoc(na, ah_tm, bh_tm, bh_tm);
        let ass_s = cp.sym(ass)?;
        cp.app2_eq(add_c, ra, ass_s)?
    };
    let r3 = {
        let ra = cp.refl(ah_tm)?;
        let cm = cp.nat_add_comm(na, ab, bh_tm);
        cp.app2_eq(add_c, ra, cm)?
    };
    let r4_raw = cp.nat_add_assoc(na, ah_tm, bh_tm, ab);
    let r4 = cp.sym(r4_raw)?;
    let mid = cp.trans_chain(&[r1, r2, r3, r4])?;
    let rec_c = cp_prove_nat_add_numeral(cp, na, ah, bh)?;
    let cc_eq = cp.app2_eq(add_c, rec_c, rec_c)?;
    let even_sum_eq = cp.trans(mid, cc_eq)?;

    match (a_odd, b_odd) {
        (false, false) => {
            let b0u = cp.nat_bit0_unfold(na, c_tm);
            let fold = cp.sym(b0u)?;
            cp.trans_chain(&[strip_eq, even_sum_eq, fold])
        }
        (true, false) | (false, true) => {
            let s1 = cp.app_eq(suc_c, even_sum_eq)?;
            let b1u = cp.nat_bit1_unfold(na, c_tm);
            let fold = cp.sym(b1u)?;
            cp.trans_chain(&[strip_eq, s1, fold])
        }
        (true, true) => {
            let s1a = cp.app_eq(suc_c, even_sum_eq)?;
            let s1 = cp.app_eq(suc_c, s1a)?;
            let sc = mk_nat_suc(cp.arena_mut(), c_tm);
            let sc_l = cp.nat_add_suc_l(na, c_tm, sc);
            let sc_r = cp.nat_add_suc_r(na, c_tm, c_tm);
            let sc_r_s = cp.app_eq(suc_c, sc_r)?;
            let sc_sc = cp.trans(sc_l, sc_r_s)?;
            let sc_sc_sym = cp.sym(sc_sc)?;
            let nz = mk_nat_zero(cp.arena_mut());
            let c_sr = cp.nat_add_suc_r(na, c_tm, nz);
            let c_zr = cp.nat_add_zero_r(na, c_tm);
            let c_zr_s = cp.app_eq(suc_c, c_zr)?;
            let c_add_s0 = cp.trans(c_sr, c_zr_s)?;
            let one_eq_s0 = cp.prove_numeral_eq_unary(na, 1)?;
            let rc = cp.refl(c_tm)?;
            let c_1_s0 = cp.app2_eq(add_c, rc, one_eq_s0)?;
            let c_add_1 = cp.trans(c_1_s0, c_add_s0)?;
            let c_add_1_sym = cp.sym(c_add_1)?;
            let c_p1 = cp_prove_nat_add_numeral(cp, na, c_val, 1)?;
            let sc_eq = cp.trans(c_add_1_sym, c_p1)?;
            let sc_sq = cp.app2_eq(add_c, sc_eq, sc_eq)?;
            let c1_tm = mk_nat_numeral(cp.arena_mut(), c_val + 1);
            let b0u = cp.nat_bit0_unfold(na, c1_tm);
            let fold = cp.sym(b0u)?;
            cp.trans_chain(&[strip_eq, s1, sc_sc_sym, sc_sq, fold])
        }
    }
}

/// Helper: simplify `INODE_MAP_SET m (ino, 0, val) ino` to `CONS val (LIST_TAIL (m ino))`
/// and `LIST_NTH (INODE_MAP_SET m (ino, 0, val) ino) 0 = SOME val`.
fn cp_inode_map_set_zero_nth0(
    cp: &mut CombProof<'_>,
    bv: &BvTheoryHashes,
    lc: &ListCombHashes,
    tr: &TransitionsHashes,
    m: TermId,
    ino: TermId,
    val: TermId,
) -> Result<(Step, Step), CombError> {
    let na = &bv.pc.na;
    let l = &na.nl.logic;
    let nat = ty_nat(cp.arena_mut());
    let s4k = ty_sector4k(cp.arena_mut());
    let ls4k = ty_list(cp.arena_mut(), s4k);
    let imap = ty_inode_map(cp.arena_mut());
    let p_ns = ty_pair(cp.arena_mut(), nat, s4k);
    let dw = ty_dirty_write(cp.arena_mut());
    let nz = mk_nat_zero(cp.arena_mut());
    let p_sv = mk_pair(cp.arena_mut(), nat, s4k, nz, val);
    let entry = mk_pair(cp.arena_mut(), nat, p_ns, ino, p_sv);

    // Unfold INODE_MAP_SET m entry
    let ims_s = {
        let a = cp.arena_mut();
        let zm = a.mk_fvar(0, imap);
        let zw = a.mk_fvar(1, dw);
        let zj = a.mk_fvar(2, nat);
        let w_ino = mk_fst(a, nat, p_ns, zw);
        let w_rest = mk_snd(a, nat, p_ns, zw);
        let w_idx = mk_fst(a, nat, s4k, w_rest);
        let w_val = mk_snd(a, nat, s4k, w_rest);
        let z0 = mk_sector4k_zero(a);
        let m_j = a.mk_app(zm, zj);
        let updated = mk_list_set_at(a, s4k, z0, w_idx, w_val, m_j);
        let eq = a.mk_eq_typed(nat, zj, w_ino);
        let cnd = mk_c_cond(a, ls4k, eq, updated, m_j);
        let rhs = mk_lam(a, 2, nat, cnd);
        let lhs = mk_inode_map_set(a, zm, zw);
        a.mk_eq_typed(imap, lhs, rhs)
    };
    let u = cp.use_lemma(tr.inode_map_set_unfold, ims_s, vec![], vec![(0, imap, m), (1, dw, entry)])?;
    let r_ino = cp.refl(ino)?;
    let s1 = cp.mk_comb(u, r_ino)?;
    let (_, _, s1_rhs) = cp.arena().dest_eq(s1.concl)?;
    let (lam_tm, _) = crate::logic::dest_app(cp.arena(), s1_rhs)?;
    let s2 = cp.beta(lam_tm, ino)?;
    let (_, _, s2_rhs) = cp.arena().dest_eq(s2.concl)?;
    let (ca, el) = crate::logic::dest_app(cp.arena(), s2_rhs)?;
    let (ca2, th) = crate::logic::dest_app(cp.arena(), ca)?;
    let (_, cond_tm) = crate::logic::dest_app(cp.arena(), ca2)?;

    let f_ino = cp.fst_pair(l, nat, p_ns, ino, p_sv)?; // FST entry = ino
    let f_ino_s = cp.sym(f_ino)?;
    let s3 = cp_cond_of_true(cp, l, ls4k, f_ino_s, th, el)?;
    let _ = cond_tm;

    // Reduce w_idx = 0 and w_val = val
    let r_rest = cp.snd_pair(l, nat, p_ns, ino, p_sv)?;
    let fst_c = cp.arena_mut().mk_const(crate::logic::C_FST, vec![nat, s4k]);
    let snd_c = cp.arena_mut().mk_const(crate::logic::C_SND, vec![nat, s4k]);
    let idx_a = cp.app_eq(fst_c, r_rest)?;
    let idx_b = cp.fst_pair(l, nat, s4k, nz, val)?;
    let idx_eq = cp.trans(idx_a, idx_b)?;
    let val_a = cp.app_eq(snd_c, r_rest)?;
    let val_b = cp.snd_pair(l, nat, s4k, nz, val)?;
    let val_eq = cp.trans(val_a, val_b)?;

    let z0 = mk_sector4k_zero(cp.arena_mut());
    let m_ino = cp.arena_mut().mk_app(m, ino);
    let set_c = cp.arena_mut().mk_const(C_LIST_SET_AT, vec![s4k]);
    let r_z0 = cp.refl(z0)?;
    let r_m = cp.refl(m_ino)?;
    let s4 = cp.app_many_eq(set_c, &[r_z0, idx_eq, val_eq, r_m])?;

    // LIST_SET_AT z0 0 val (m ino) = CONS val (LIST_TAIL (m ino))
    let lsz_s = {
        let a = cp.arena_mut();
        let tv0 = a.ty_var(0);
        let l0 = ty_list(a, tv0);
        let zdef = a.mk_fvar(0, tv0);
        let zv = a.mk_fvar(2, tv0);
        let zxs = a.mk_fvar(3, l0);
        let lhs = mk_list_set_at(a, tv0, zdef, nz, zv, zxs);
        let tl = mk_list_tail(a, tv0, zxs);
        let rhs = mk_cons(a, tv0, zv, tl);
        a.mk_eq_typed(l0, lhs, rhs)
    };
    let s5 = cp.use_lemma(
        lc.list_set_at_zero,
        lsz_s,
        vec![(0, s4k)],
        vec![(0, s4k, z0), (2, s4k, val), (3, ls4k, m_ino)],
    )?;
    let map_eq = cp.trans_chain(&[s1, s2, s3, s4, s5])?;

    let nth_c = cp.arena_mut().mk_const(crate::godel_switch::C_LIST_NTH, vec![s4k]);
    let r_nz = cp.refl(nz)?;
    let n1 = cp.app2_eq(nth_c, map_eq, r_nz)?;
    let tl_m = mk_list_tail(cp.arena_mut(), s4k, m_ino);
    let n2 = cp_list_nth_cons_zero(cp, na, s4k, val, tl_m)?;
    let nth_eq = cp.trans(n1, n2)?;
    Ok((map_eq, nth_eq))
}

/// Helper: simplify `APPLY_WRITE_LIST m [(ino, 0, val)]` to `INODE_MAP_SET m (ino, 0, val)`.
fn cp_apply_write_list_singleton(
    cp: &mut CombProof<'_>,
    tr: &TransitionsHashes,
    m: TermId,
    entry: TermId,
) -> Result<Step, CombError> {
    let imap = ty_inode_map(cp.arena_mut());
    let dw = ty_dirty_write(cp.arena_mut());
    let dwl = ty_list(cp.arena_mut(), dw);
    let nil_dw = mk_nil(cp.arena_mut(), dw);
    let awc_s = {
        let a = cp.arena_mut();
        let zm = a.mk_fvar(0, imap);
        let zh = a.mk_fvar(2, dw);
        let zt = a.mk_fvar(3, dwl);
        let cht = mk_cons(a, dw, zh, zt);
        let lhs = mk_apply_write_list(a, zm, cht);
        let m1 = mk_inode_map_set(a, zm, zh);
        let rhs = mk_apply_write_list(a, m1, zt);
        a.mk_eq_typed(imap, lhs, rhs)
    };
    let s1 = cp.use_lemma(
        tr.apply_write_list_cons,
        awc_s,
        vec![],
        vec![(0, imap, m), (2, dw, entry), (3, dwl, nil_dw)],
    )?;
    let m1 = mk_inode_map_set(cp.arena_mut(), m, entry);
    let awn_s = {
        let a = cp.arena_mut();
        let zm = a.mk_fvar(0, imap);
        let lhs = mk_apply_write_list(a, zm, nil_dw);
        a.mk_eq_typed(imap, lhs, zm)
    };
    let s2 = cp.use_lemma(tr.apply_write_list_nil, awn_s, vec![], vec![(0, imap, m1)])?;
    cp.trans(s1, s2)
}

/// Theorem 3: `torn_sector_detected_fail_closed`
/// Under `COLLISION_FREE_ON h seen` and `MEM orig_pre seen`, any torn sector or
/// `LyingDrive` bit-flip satisfying the corruption condition causes `RECOVERY_LOAD`
/// to return `(NONE, DISK_LOG_FAULT d EV_CORRUPT)` (fail-closed, never accepts).
fn admit_torn_sector_detected_fail_closed(
    core: &mut Core,
    bv: &BvTheoryHashes,
    fr: &FramingHashes,
) -> Result<Hash, CombError> {
    let l = &bv.pc.na.nl.logic;
    admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let u64_t = ty_bv64(cp.arena_mut());
        let d128 = ty_digest128(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let s4k = ty_sector4k(cp.arena_mut());
        let disk = ty_posix_disk(cp.arena_mut());
        let h_ty = ty_hash_fn(cp.arena_mut());
        let seen_ty = ty_list(cp.arena_mut(), bs);
        let parsed_t = ty_parsed_blk(cp.arena_mut());
        let ver_t = ty_verified_blk(cp.arena_mut());
        let opt_p = ty_option(cp.arena_mut(), parsed_t);
        let opt_v = ty_option(cp.arena_mut(), ver_t);
        let opt_ino = ty_option(cp.arena_mut(), nat);
        let opt_s4k = ty_option(cp.arena_mut(), s4k);
        let p3_ty = ty_pair(cp.arena_mut(), bs, d128);
        let p2_ty = ty_pair(cp.arena_mut(), d128, p3_ty);
        let p1_ty = ty_pair(cp.arena_mut(), u64_t, p2_ty);

        let vh = cp.arena_mut().mk_fvar(0, h_ty);
        let vseen = cp.arena_mut().mk_fvar(1, seen_ty);
        let vprev = cp.arena_mut().mk_fvar(2, d128);
        let vorig = cp.arena_mut().mk_fvar(3, bs);
        let vd = cp.arena_mut().mk_fvar(4, disk);
        let vdir = cp.arena_mut().mk_fvar(5, nat);
        let vname = cp.arena_mut().mk_fvar(6, bs);
        let vino = cp.arena_mut().mk_fvar(7, nat);
        let vbad = cp.arena_mut().mk_fvar(8, s4k);

        let raw_bad = mk_sector4k_to_bytes(cp.arena_mut(), vbad);

        let mk_corrupt_cond = |a: &mut HolArena, h: TermId, seen: TermId, prev: TermId, orig: TermId, raw: TermId| -> TermId {
            let vt = a.mk_fvar(15, parsed_t);
            let ep = mk_fst(a, u64_t, p1_ty, vt);
            let r1 = mk_snd(a, u64_t, p1_ty, vt);
            let sq = mk_fst(a, u64_t, p2_ty, r1);
            let r2 = mk_snd(a, u64_t, p2_ty, r1);
            let pv = mk_fst(a, d128, p3_ty, r2);
            let r3 = mk_snd(a, d128, p3_ty, r2);
            let pl = mk_fst(a, bs, d128, r3);
            let dg = mk_snd(a, bs, d128, r3);
            let pre = mk_disk_blk_preimage(a, ep, sq, pv, pl);
            let h_orig = a.mk_app(h, orig);
            let pr = mk_parse_disk_blk(a, raw);
            let st = mk_some(a, parsed_t, vt);
            let p_eq = a.mk_eq_typed(opt_p, pr, st);
            let eq_pv = a.mk_eq_typed(d128, pv, prev);
            let c1 = mk_c_not(a, eq_pv);
            let eq_dg = a.mk_eq_typed(d128, dg, h_orig);
            let neq_dg = mk_c_not(a, eq_dg);
            let eq_pre = a.mk_eq_typed(bs, pre, orig);
            let c2 = mk_c_and(a, neq_dg, eq_pre);
            let m_pre = mk_list_mem(a, bs, pre, seen);
            let neq_pre = mk_c_not(a, eq_pre);
            let c3b = mk_c_and(a, m_pre, neq_pre);
            let c3 = mk_c_and(a, eq_dg, c3b);
            let d23 = mk_c_or(a, c2, c3);
            let d123 = mk_c_or(a, c1, d23);
            let imp = mk_c_imp(a, p_eq, d123);
            mk_c_forall(a, 15, parsed_t, imp)
        };

        let h1_tm = mk_collision_free_on(cp.arena_mut(), vh, vseen);
        let h2_tm = mk_list_mem(cp.arena_mut(), bs, vorig, vseen);
        let h3_tm = {
            let a = cp.arena_mut();
            let ddir = mk_disk_durable_dir(a, vd);
            let k = mk_pair(a, nat, bs, vdir, vname);
            let lhs = a.mk_app(ddir, k);
            let rhs = mk_some(a, nat, vino);
            a.mk_eq_typed(opt_ino, lhs, rhs)
        };
        let h4_tm = {
            let a = cp.arena_mut();
            let dinos = mk_disk_durable_inodes(a, vd);
            let lst = a.mk_app(dinos, vino);
            let nz = mk_nat_zero(a);
            let lhs = mk_list_nth(a, s4k, lst, nz);
            let rhs = mk_some(a, s4k, vbad);
            a.mk_eq_typed(opt_s4k, lhs, rhs)
        };
        let h5_tm = mk_corrupt_cond(cp.arena_mut(), vh, vseen, vprev, vorig, raw_bad);

        let h1 = cp.assume(h1_tm);
        let h2 = cp.assume(h2_tm);
        let h3 = cp.assume(h3_tm);
        let h4 = cp.assume(h4_tm);
        let h5 = cp.assume(h5_tm);

        let vcn_s = {
            let a = cp.arena_mut();
            let zh = a.mk_fvar(0, h_ty);
            let zseen = a.mk_fvar(1, seen_ty);
            let zprev = a.mk_fvar(2, d128);
            let zorig = a.mk_fvar(3, bs);
            let zraw = a.mk_fvar(4, bs);
            let c1 = mk_collision_free_on(a, zh, zseen);
            let c2 = mk_list_mem(a, bs, zorig, zseen);
            let c3 = mk_corrupt_cond(a, zh, zseen, zprev, zorig, zraw);
            let ver = mk_verify_disk_blk(a, zh, zprev, zraw);
            let n_v = mk_none(a, ver_t);
            let eq = a.mk_eq_typed(opt_v, ver, n_v);
            let i3 = mk_c_imp(a, c3, eq);
            let i2 = mk_c_imp(a, c2, i3);
            mk_c_imp(a, c1, i2)
        };
        let vcn = cp.use_lemma(
            fr.verify_disk_blk_corrupt_none,
            vcn_s,
            vec![],
            vec![
                (0, h_ty, vh),
                (1, seen_ty, vseen),
                (2, d128, vprev),
                (3, bs, vorig),
                (4, bs, raw_bad),
            ],
        )?;
        let v1 = cp.mp(l, vcn, h1)?;
        let v2 = cp.mp(l, v1, h2)?;
        let ver_none = cp.mp(l, v2, h5)?;

        let res = cp_recovery_load_corrupt(
            cp, bv, fr, vh, vprev, vd, vdir, vname, vino, vbad, h3, h4, ver_none,
        )?;
        cp.disch_many(l, &[h1_tm, h2_tm, h3_tm, h4_tm, h5_tm], res)
    })
}

/// Theorem 4: `wal_chain_corrupt_detected_fail_closed`
/// Under `COLLISION_FREE_ON h seen` and `MEM orig_pre seen`, any torn/corrupted WAL
/// sector at the head of `WAL_SCAN` immediately halts fail-closed returning
/// `([], DISK_LOG_FAULT d EV_WAL_TORN)`.
fn admit_wal_chain_corrupt_detected_fail_closed(
    core: &mut Core,
    bv: &BvTheoryHashes,
    fr: &FramingHashes,
) -> Result<Hash, CombError> {
    let na = &bv.pc.na;
    let l = &na.nl.logic;
    admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let u64_t = ty_bv64(cp.arena_mut());
        let d128 = ty_digest128(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let s4k = ty_sector4k(cp.arena_mut());
        let ls4k = ty_list(cp.arena_mut(), s4k);
        let disk = ty_posix_disk(cp.arena_mut());
        let h_ty = ty_hash_fn(cp.arena_mut());
        let seen_ty = ty_list(cp.arena_mut(), bs);
        let parsed_t = ty_parsed_blk(cp.arena_mut());
        let ver_t = ty_verified_blk(cp.arena_mut());
        let lver = ty_list(cp.arena_mut(), ver_t);
        let opt_p = ty_option(cp.arena_mut(), parsed_t);
        let opt_v = ty_option(cp.arena_mut(), ver_t);
        let res_ty = ty_pair(cp.arena_mut(), lver, disk);
        let p3_ty = ty_pair(cp.arena_mut(), bs, d128);
        let p2_ty = ty_pair(cp.arena_mut(), d128, p3_ty);
        let p1_ty = ty_pair(cp.arena_mut(), u64_t, p2_ty);
        let p_sb = ty_pair(cp.arena_mut(), u64_t, bs);

        let vh = cp.arena_mut().mk_fvar(0, h_ty);
        let vseen = cp.arena_mut().mk_fvar(1, seen_ty);
        let vprev = cp.arena_mut().mk_fvar(2, d128);
        let vorig = cp.arena_mut().mk_fvar(3, bs);
        let vbad = cp.arena_mut().mk_fvar(4, s4k);
        let vrest = cp.arena_mut().mk_fvar(5, ls4k);
        let vseq = cp.arena_mut().mk_fvar(6, u64_t);
        let vd = cp.arena_mut().mk_fvar(7, disk);

        let raw_bad = mk_sector4k_to_bytes(cp.arena_mut(), vbad);

        let mk_corrupt_cond = |a: &mut HolArena, h: TermId, seen: TermId, prev: TermId, orig: TermId, raw: TermId| -> TermId {
            let vt = a.mk_fvar(15, parsed_t);
            let ep = mk_fst(a, u64_t, p1_ty, vt);
            let r1 = mk_snd(a, u64_t, p1_ty, vt);
            let sq = mk_fst(a, u64_t, p2_ty, r1);
            let r2 = mk_snd(a, u64_t, p2_ty, r1);
            let pv = mk_fst(a, d128, p3_ty, r2);
            let r3 = mk_snd(a, d128, p3_ty, r2);
            let pl = mk_fst(a, bs, d128, r3);
            let dg = mk_snd(a, bs, d128, r3);
            let pre = mk_disk_blk_preimage(a, ep, sq, pv, pl);
            let h_orig = a.mk_app(h, orig);
            let pr = mk_parse_disk_blk(a, raw);
            let st = mk_some(a, parsed_t, vt);
            let p_eq = a.mk_eq_typed(opt_p, pr, st);
            let eq_pv = a.mk_eq_typed(d128, pv, prev);
            let c1 = mk_c_not(a, eq_pv);
            let eq_dg = a.mk_eq_typed(d128, dg, h_orig);
            let neq_dg = mk_c_not(a, eq_dg);
            let eq_pre = a.mk_eq_typed(bs, pre, orig);
            let c2 = mk_c_and(a, neq_dg, eq_pre);
            let m_pre = mk_list_mem(a, bs, pre, seen);
            let neq_pre = mk_c_not(a, eq_pre);
            let c3b = mk_c_and(a, m_pre, neq_pre);
            let c3 = mk_c_and(a, eq_dg, c3b);
            let d23 = mk_c_or(a, c2, c3);
            let d123 = mk_c_or(a, c1, d23);
            let imp = mk_c_imp(a, p_eq, d123);
            mk_c_forall(a, 15, parsed_t, imp)
        };

        let h1_tm = mk_collision_free_on(cp.arena_mut(), vh, vseen);
        let h2_tm = mk_list_mem(cp.arena_mut(), bs, vorig, vseen);
        let h3_tm = mk_corrupt_cond(cp.arena_mut(), vh, vseen, vprev, vorig, raw_bad);
        let h1 = cp.assume(h1_tm);
        let h2 = cp.assume(h2_tm);
        let h3 = cp.assume(h3_tm);

        let vcn_s = {
            let a = cp.arena_mut();
            let zh = a.mk_fvar(0, h_ty);
            let zseen = a.mk_fvar(1, seen_ty);
            let zprev = a.mk_fvar(2, d128);
            let zorig = a.mk_fvar(3, bs);
            let zraw = a.mk_fvar(4, bs);
            let c1 = mk_collision_free_on(a, zh, zseen);
            let c2 = mk_list_mem(a, bs, zorig, zseen);
            let c3 = mk_corrupt_cond(a, zh, zseen, zprev, zorig, zraw);
            let ver = mk_verify_disk_blk(a, zh, zprev, zraw);
            let n_v = mk_none(a, ver_t);
            let eq = a.mk_eq_typed(opt_v, ver, n_v);
            let i3 = mk_c_imp(a, c3, eq);
            let i2 = mk_c_imp(a, c2, i3);
            mk_c_imp(a, c1, i2)
        };
        let vcn = cp.use_lemma(
            fr.verify_disk_blk_corrupt_none,
            vcn_s,
            vec![],
            vec![
                (0, h_ty, vh),
                (1, seen_ty, vseen),
                (2, d128, vprev),
                (3, bs, vorig),
                (4, bs, raw_bad),
            ],
        )?;
        let v1 = cp.mp(l, vcn, h1)?;
        let v2 = cp.mp(l, v1, h2)?;
        let ver_none = cp.mp(l, v2, h3)?;

        // Unfold WAL_SCAN h (CONS vbad vrest) vprev vseq vd using wal_scan_cons
        let wsc_s = {
            let a = cp.arena_mut();
            let zh = a.mk_fvar(0, h_ty);
            let zp = a.mk_fvar(2, d128);
            let zseq = a.mk_fvar(3, u64_t);
            let zd = a.mk_fvar(4, disk);
            let zhd = a.mk_fvar(11, s4k);
            let ztl = a.mk_fvar(12, ls4k);
            let zv = a.mk_fvar(10, ver_t);
            let cht = mk_cons(a, s4k, zhd, ztl);
            let lhs = mk_wal_scan(a, zh, cht, zp, zseq, zd);
            let v_ep = mk_fst(a, u64_t, p_sb, zv);
            let v_r = mk_snd(a, u64_t, p_sb, zv);
            let v_sq = mk_fst(a, u64_t, bs, v_r);
            let v_pl = mk_snd(a, u64_t, bs, v_r);
            let pre = mk_disk_blk_preimage(a, v_ep, v_sq, zp, v_pl);
            let next_p = a.mk_app(zh, pre);
            let b1 = mk_bv64_one(a);
            let next_s = mk_bv64_add(a, zseq, b1);
            let rec_r = mk_wal_scan(a, zh, ztl, next_p, next_s, zd);
            let rf = mk_fst(a, lver, disk, rec_r);
            let rs = mk_snd(a, lver, disk, rec_r);
            let c_vr = mk_cons(a, ver_t, zv, rf);
            let on_good = mk_pair(a, lver, disk, c_vr, rs);
            let n_v = mk_nil(a, ver_t);
            let ev_seq = a.mk_const0(C_EV_WAL_SEQ);
            let lf_seq = mk_disk_log_fault(a, zd, ev_seq);
            let on_seq_bad = mk_pair(a, lver, disk, n_v, lf_seq);
            let eq_sq = a.mk_eq_typed(u64_t, v_sq, zseq);
            let cnd = mk_c_cond(a, res_ty, eq_sq, on_good, on_seq_bad);
            let on_some = mk_lam(a, 10, ver_t, cnd);
            let ev_torn = a.mk_const0(C_EV_WAL_TORN);
            let lf_torn = mk_disk_log_fault(a, zd, ev_torn);
            let on_torn = mk_pair(a, lver, disk, n_v, lf_torn);
            let raw_hd = mk_sector4k_to_bytes(a, zhd);
            let ver_sec = mk_verify_disk_blk(a, zh, zp, raw_hd);
            let rhs = mk_opt_case(a, ver_t, res_ty, ver_sec, on_torn, on_some);
            a.mk_eq_typed(res_ty, lhs, rhs)
        };
        let u = cp.use_lemma(
            fr.wal_scan_cons,
            wsc_s,
            vec![],
            vec![
                (0, h_ty, vh),
                (2, d128, vprev),
                (3, u64_t, vseq),
                (4, disk, vd),
                (11, s4k, vbad),
                (12, ls4k, vrest),
            ],
        )?;
        let (_, _, u_rhs) = cp.arena().dest_eq(u.concl)?;
        let (oc2, on_some) = crate::logic::dest_app(cp.arena(), u_rhs)?;
        let (_, on_torn) = crate::logic::dest_app(cp.arena(), oc2)?;
        let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![ver_t, res_ty]);
        let r_ot = cp.refl(on_torn)?;
        let r_os = cp.refl(on_some)?;
        let s1 = cp.app_many_eq(oc_c, &[ver_none, r_ot, r_os])?;
        let s2 = cp_opt_case_none(cp, na, ver_t, res_ty, on_torn, on_some)?;
        let res = cp.trans_chain(&[u, s1, s2])?;
        cp.disch_many(l, &[h1_tm, h2_tm, h3_tm], res)
    })
}

/// Theorem 2: `wal_append_fsync_durable_on_ack`
/// Appending a valid hash-chained WAL record `rec_sec` (`seq = 0`) + `DISK_FSYNC_FILE`
/// prior to `Acked` ensures:
/// 1. For every honest crash schedule `sched`, `WAL_RECOVER h prev (CRASH_STEP d_fsynced sched) wal_ino`
///    recovers exact `([(ep, 0, pl)], CRASH_STEP d_fsynced sched)`.
/// 2. If a trailing torn/corrupt sector `torn_sec` (`VERIFY_DISK_BLK = NONE`) follows `rec_sec`,
///    `WAL_SCAN` recovers `[(ep, 0, pl)]` and truncates the torn tail fail-closed with `EV_WAL_TORN`.
fn admit_wal_append_fsync_durable_on_ack(
    core: &mut Core,
    bv: &BvTheoryHashes,
    lc: &ListCombHashes,
    ct: &CoreTypesHashes,
    tr: &TransitionsHashes,
    fr: &FramingHashes,
) -> Result<Hash, CombError> {
    let na = &bv.pc.na;
    let nl = &na.nl;
    let l = &nl.logic;
    admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let nat = ty_nat(cp.arena_mut());
        let u64_t = ty_bv64(cp.arena_mut());
        let d128 = ty_digest128(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let s4k = ty_sector4k(cp.arena_mut());
        let ls4k = ty_list(cp.arena_mut(), s4k);
        let disk = ty_posix_disk(cp.arena_mut());
        let sc = ty_crash_sched(cp.arena_mut());
        let dw = ty_dirty_write(cp.arena_mut());
        let dwl = ty_list(cp.arena_mut(), dw);
        let p_ns = ty_pair(cp.arena_mut(), nat, s4k);
        let h_ty = ty_hash_fn(cp.arena_mut());
        let ver_t = ty_verified_blk(cp.arena_mut());
        let lver = ty_list(cp.arena_mut(), ver_t);
        let opt_v = ty_option(cp.arena_mut(), ver_t);
        let res_ty = ty_pair(cp.arena_mut(), lver, disk);
        let p_sb = ty_pair(cp.arena_mut(), u64_t, bs);

        let vh = cp.arena_mut().mk_fvar(0, h_ty);
        let vprev = cp.arena_mut().mk_fvar(1, d128);
        let vd = cp.arena_mut().mk_fvar(2, disk);
        let vwino = cp.arena_mut().mk_fvar(3, nat);
        let vsec = cp.arena_mut().mk_fvar(4, s4k);
        let vep = cp.arena_mut().mk_fvar(5, u64_t);
        let vpl = cp.arena_mut().mk_fvar(6, bs);
        let vsc = cp.arena_mut().mk_fvar(7, sc);
        let vtorn = cp.arena_mut().mk_fvar(8, s4k);

        let nz = mk_nat_zero(cp.arena_mut());
        let b0 = mk_bv64_zero(cp.arena_mut());
        let b1 = mk_bv64_one(cp.arena_mut());
        let rec_v = {
            let a = cp.arena_mut();
            let p1 = mk_pair(a, u64_t, bs, b0, vpl);
            mk_pair(a, u64_t, p_sb, vep, p1)
        };
        let next_p = {
            let a = cp.arena_mut();
            let pre = mk_disk_blk_preimage(a, vep, b0, vprev, vpl);
            a.mk_app(vh, pre)
        };

        let h_dw_tm = {
            let a = cp.arena_mut();
            let dw_d = mk_disk_dirty_writes(a, vd);
            let n0 = mk_nil(a, dw);
            a.mk_eq_typed(dwl, dw_d, n0)
        };
        let h_empty_tm = {
            let a = cp.arena_mut();
            let di = mk_disk_durable_inodes(a, vd);
            let app = a.mk_app(di, vwino);
            let n0 = mk_nil(a, s4k);
            a.mk_eq_typed(ls4k, app, n0)
        };
        let h_ver_tm = {
            let a = cp.arena_mut();
            let raw = mk_sector4k_to_bytes(a, vsec);
            let ver = mk_verify_disk_blk(a, vh, vprev, raw);
            let sv = mk_some(a, ver_t, rec_v);
            a.mk_eq_typed(opt_v, ver, sv)
        };
        let h_torn_tm = {
            let a = cp.arena_mut();
            let raw = mk_sector4k_to_bytes(a, vtorn);
            let ver = mk_verify_disk_blk(a, vh, next_p, raw);
            let nv = mk_none(a, ver_t);
            a.mk_eq_typed(opt_v, ver, nv)
        };
        let h_hon_tm = mk_honest_drive(cp.arena_mut(), vsc);

        let h_dw = cp.assume(h_dw_tm);
        let h_empty = cp.assume(h_empty_tm);
        let h_ver = cp.assume(h_ver_tm);
        let h_torn = cp.assume(h_torn_tm);
        let h_hon = cp.assume(h_hon_tm);

        let d_wr = mk_disk_write_sector(cp.arena_mut(), vd, vwino, nz, vsec);
        let d_fs = mk_disk_fsync_file(cp.arena_mut(), d_wr, vwino);
        let d_cr = mk_crash_step(cp.arena_mut(), d_fs, vsc);

        // 1. dirty_writes d_wr = [(vwino, 0, vsec)]
        let entry = {
            let a = cp.arena_mut();
            let p_sv = mk_pair(a, nat, s4k, nz, vsec);
            mk_pair(a, nat, p_ns, vwino, p_sv)
        };
        let nil_dw = mk_nil(cp.arena_mut(), dw);
        let single_dw = mk_cons(cp.arena_mut(), dw, entry, nil_dw);
        let dw_wr_1 = cp_disk_write_proj(cp, ct, tr, vd, vwino, nz, vsec, 2, C_DISK_DIRTY_WRITES)?;
        let app_c = cp.arena_mut().mk_const(C_APPEND, vec![dw]);
        let r_sg = cp.refl(single_dw)?;
        let dw_wr_2 = cp.app2_eq(app_c, h_dw, r_sg)?;
        let dw_wr_3 = cp_append_nil(cp, nl, dw, single_dw)?;
        let dw_wr_eq = cp.trans_chain(&[dw_wr_1, dw_wr_2, dw_wr_3])?;

        // 2. durable_inodes d_wr = durable_inodes vd
        let di_wr_eq = cp_disk_write_proj(cp, ct, tr, vd, vwino, nz, vsec, 1, C_DISK_DURABLE_INODES)?;

        // 3. durable_inodes d_fs vwino = [vsec]
        let di_fs_1 = cp_disk_fsync_file_proj(cp, ct, tr, d_wr, vwino, 1, C_DISK_DURABLE_INODES)?;
        let is_ino = {
            let a = cp.arena_mut();
            let vw = a.mk_fvar(2, dw);
            let f = mk_fst(a, nat, p_ns, vw);
            let eq = a.mk_eq_typed(nat, f, vwino);
            mk_lam(a, 2, dw, eq)
        };
        let flt_c = cp.arena_mut().mk_const(C_LIST_FILTER, vec![dw]);
        let r_ii = cp.refl(is_ino)?;
        let flt_1 = cp.app2_eq(flt_c, r_ii, dw_wr_eq)?;
        let flt_2 = cp_filter_cons(cp, lc, dw, is_ino, entry, nil_dw)?;
        let flt_nil = cp_filter_nil(cp, lc, dw, is_ino)?;
        let b_ii = cp.beta(is_ino, entry)?;
        let p_sv = mk_pair(cp.arena_mut(), nat, s4k, nz, vsec);
        let f_ent = cp.fst_pair(l, nat, p_ns, vwino, p_sv)?;
        let ii_true = cp.eq_mp_rev(b_ii, f_ent)?;
        let (_, _, flt2_rhs) = cp.arena().dest_eq(flt_2.concl)?;
        let (ca, el) = crate::logic::dest_app(cp.arena(), flt2_rhs)?;
        let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
        let flt_3 = cp_cond_of_true(cp, l, dwl, ii_true, th, el)?;
        let cons_e = {
            let a = cp.arena_mut();
            let cc = a.mk_const(C_CONS, vec![dw]);
            a.mk_app(cc, entry)
        };
        let flt_4 = cp.app_eq(cons_e, flt_nil)?;
        let flt_eq = cp.trans_chain(&[flt_1, flt_2, flt_3, flt_4])?; // filter is_ino (dw d_wr) = [entry]

        let awl_c = cp.arena_mut().mk_const0(C_APPLY_WRITE_LIST);
        let di_fs_2 = cp.app2_eq(awl_c, di_wr_eq, flt_eq)?;
        let di_vd = mk_disk_durable_inodes(cp.arena_mut(), vd);
        let di_fs_3 = cp_apply_write_list_singleton(cp, tr, di_vd, entry)?;
        let di_fs_eq = cp.trans_chain(&[di_fs_1, di_fs_2, di_fs_3])?;
        let r_wino = cp.refl(vwino)?;
        let di_fs_w1 = cp.mk_comb(di_fs_eq, r_wino)?;
        let (ims_eq, _) = cp_inode_map_set_zero_nth0(cp, bv, lc, tr, di_vd, vwino, vsec)?;
        let di_fs_w2 = cp.trans(di_fs_w1, ims_eq)?; // durable_inodes d_fs vwino = CONS vsec (LIST_TAIL (di vd vwino))
        let tl_c = cp.arena_mut().mk_const(C_LIST_TAIL, vec![s4k]);
        let tl_1 = cp.app_eq(tl_c, h_empty)?;
        let tn_s = {
            let a = cp.arena_mut();
            let tv0 = a.ty_var(0);
            let l0 = ty_list(a, tv0);
            let n0 = mk_nil(a, tv0);
            let lhs = mk_list_tail(a, tv0, n0);
            a.mk_eq_typed(l0, lhs, n0)
        };
        let tl_2 = cp.use_lemma(lc.list_tail_nil, tn_s, vec![(0, s4k)], vec![])?;
        let tl_eq = cp.trans(tl_1, tl_2)?;
        let cons_s = {
            let a = cp.arena_mut();
            let cc = a.mk_const(C_CONS, vec![s4k]);
            a.mk_app(cc, vsec)
        };
        let di_fs_w3 = cp.app_eq(cons_s, tl_eq)?;
        let di_fs_w = cp.trans(di_fs_w2, di_fs_w3)?; // durable_inodes d_fs vwino = [vsec]

        // 4. Crash preserves durable_inodes d_fs vwino (fsync_file_clears_inode_dirty!)
        let cln_w = {
            let fcid_s = {
                let a = cp.arena_mut();
                let zd = a.mk_fvar(0, disk);
                let zi = a.mk_fvar(1, nat);
                let zz = a.mk_fvar(3, dw);
                let fs_d = mk_disk_fsync_file(a, zd, zi);
                let dw_fs = mk_disk_dirty_writes(a, fs_d);
                let m = mk_list_mem(a, dw, zz, dw_fs);
                let f = mk_fst(a, nat, p_ns, zz);
                let eq = a.mk_eq_typed(nat, f, zi);
                let neq = mk_c_not(a, eq);
                mk_c_imp(a, m, neq)
            };
            let vz = cp.arena_mut().mk_fvar(91, dw);
            let inst = cp.use_lemma(
                tr.fsync_file_clears_inode_dirty,
                fcid_s,
                vec![],
                vec![(0, disk, d_wr), (1, nat, vwino), (3, dw, vz)],
            )?;
            cp.forall_intro(l, 91, dw, inst)?
        };
        let cr_w1 = cp_crash_preserves_clean_inode(cp, bv, tr, d_fs, vsc, vwino, h_hon, cln_w)?;
        let cr_w = cp.trans(cr_w1, di_fs_w)?; // durable_inodes d_cr vwino = [vsec]

        // Helper closure to evaluate WAL_SCAN on `CONS vsec tail`
        let eval_wal_scan_step = |cp: &mut CombProof<'_>, tail: TermId, tail_res_eq: Step, tail_list: TermId, tail_disk: TermId| -> Result<Step, CombError> {
            let wsc_s = {
                let a = cp.arena_mut();
                let zh = a.mk_fvar(0, h_ty);
                let zp = a.mk_fvar(2, d128);
                let zseq = a.mk_fvar(3, u64_t);
                let zd = a.mk_fvar(4, disk);
                let zhd = a.mk_fvar(11, s4k);
                let ztl = a.mk_fvar(12, ls4k);
                let zv = a.mk_fvar(10, ver_t);
                let cht = mk_cons(a, s4k, zhd, ztl);
                let lhs = mk_wal_scan(a, zh, cht, zp, zseq, zd);
                let v_ep = mk_fst(a, u64_t, p_sb, zv);
                let v_r = mk_snd(a, u64_t, p_sb, zv);
                let v_sq = mk_fst(a, u64_t, bs, v_r);
                let v_pl = mk_snd(a, u64_t, bs, v_r);
                let pre = mk_disk_blk_preimage(a, v_ep, v_sq, zp, v_pl);
                let np = a.mk_app(zh, pre);
                let ns = mk_bv64_add(a, zseq, b1);
                let rec_r = mk_wal_scan(a, zh, ztl, np, ns, zd);
                let rf = mk_fst(a, lver, disk, rec_r);
                let rs = mk_snd(a, lver, disk, rec_r);
                let c_vr = mk_cons(a, ver_t, zv, rf);
                let on_good = mk_pair(a, lver, disk, c_vr, rs);
                let n_v = mk_nil(a, ver_t);
                let ev_seq = a.mk_const0(C_EV_WAL_SEQ);
                let lf_seq = mk_disk_log_fault(a, zd, ev_seq);
                let on_seq_bad = mk_pair(a, lver, disk, n_v, lf_seq);
                let eq_sq = a.mk_eq_typed(u64_t, v_sq, zseq);
                let cnd = mk_c_cond(a, res_ty, eq_sq, on_good, on_seq_bad);
                let on_some = mk_lam(a, 10, ver_t, cnd);
                let ev_torn = a.mk_const0(C_EV_WAL_TORN);
                let lf_torn = mk_disk_log_fault(a, zd, ev_torn);
                let on_torn = mk_pair(a, lver, disk, n_v, lf_torn);
                let raw_hd = mk_sector4k_to_bytes(a, zhd);
                let ver_sec = mk_verify_disk_blk(a, zh, zp, raw_hd);
                let rhs = mk_opt_case(a, ver_t, res_ty, ver_sec, on_torn, on_some);
                a.mk_eq_typed(res_ty, lhs, rhs)
            };
            let u = cp.use_lemma(
                fr.wal_scan_cons,
                wsc_s,
                vec![],
                vec![
                    (0, h_ty, vh),
                    (2, d128, vprev),
                    (3, u64_t, b0),
                    (4, disk, d_cr),
                    (11, s4k, vsec),
                    (12, ls4k, tail),
                ],
            )?;
            let (_, _, u_rhs) = cp.arena().dest_eq(u.concl)?;
            let (oc2, on_some) = crate::logic::dest_app(cp.arena(), u_rhs)?;
            let (_, on_torn) = crate::logic::dest_app(cp.arena(), oc2)?;
            let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![ver_t, res_ty]);
            let r_ot = cp.refl(on_torn)?;
            let r_os = cp.refl(on_some)?;
            let s1 = cp.app_many_eq(oc_c, &[h_ver, r_ot, r_os])?;
            let s2 = cp_opt_case_some(cp, na, ver_t, res_ty, rec_v, on_torn, on_some)?;
            let s3 = cp.beta(on_some, rec_v)?;
            let (_, _, s3_rhs) = cp.arena().dest_eq(s3.concl)?;
            let (ca, el) = crate::logic::dest_app(cp.arena(), s3_rhs)?;
            let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;

            let p_b0_pl = mk_pair(cp.arena_mut(), u64_t, bs, b0, vpl);
            let pr_ep = cp.fst_pair(l, u64_t, p_sb, vep, p_b0_pl)?;
            let pr_r = cp.snd_pair(l, u64_t, p_sb, vep, p_b0_pl)?;
            let fst_sb = cp.arena_mut().mk_const(crate::logic::C_FST, vec![u64_t, bs]);
            let snd_sb = cp.arena_mut().mk_const(crate::logic::C_SND, vec![u64_t, bs]);
            let sq_a = cp.app_eq(fst_sb, pr_r)?;
            let sq_b = cp.fst_pair(l, u64_t, bs, b0, vpl)?;
            let pr_sq = cp.trans(sq_a, sq_b)?;
            let pl_a = cp.app_eq(snd_sb, pr_r)?;
            let pl_b = cp.snd_pair(l, u64_t, bs, b0, vpl)?;
            let pr_pl = cp.trans(pl_a, pl_b)?;

            let s4 = cp_cond_of_true(cp, l, res_ty, pr_sq, th, el)?;
            // Reduce next_p in recursive call
            let pre_c = cp.arena_mut().mk_const0(C_DISK_BLK_PREIMAGE);
            let r_vp = cp.refl(vprev)?;
            let pre_eq = cp.app_many_eq(pre_c, &[pr_ep, pr_sq, r_vp, pr_pl])?;
            let np_eq = cp.app_eq(vh, pre_eq)?;
            let ws_c = cp.arena_mut().mk_const0(C_WAL_SCAN);
            let r_vh = cp.refl(vh)?;
            let r_tl = cp.refl(tail)?;
            let next_s = mk_bv64_add(cp.arena_mut(), b0, b1);
            let r_ns = cp.refl(next_s)?;
            let r_dcr = cp.refl(d_cr)?;
            let rec_eq1 = cp.app_many_eq(ws_c, &[r_vh, r_tl, np_eq, r_ns, r_dcr])?;
            let rec_eq = cp.trans(rec_eq1, tail_res_eq)?;

            let fst_r = cp.arena_mut().mk_const(crate::logic::C_FST, vec![lver, disk]);
            let snd_r = cp.arena_mut().mk_const(crate::logic::C_SND, vec![lver, disk]);
            let f1 = cp.app_eq(fst_r, rec_eq)?;
            let f2 = cp.fst_pair(l, lver, disk, tail_list, tail_disk)?;
            let f_eq = cp.trans(f1, f2)?;
            let d1 = cp.app_eq(snd_r, rec_eq)?;
            let d2 = cp.snd_pair(l, lver, disk, tail_list, tail_disk)?;
            let d_eq = cp.trans(d1, d2)?;
            let cons_rv = {
                let a = cp.arena_mut();
                let cc = a.mk_const(C_CONS, vec![ver_t]);
                a.mk_app(cc, rec_v)
            };
            let cf_eq = cp.app_eq(cons_rv, f_eq)?;
            let pair_c = cp.arena_mut().mk_const(C_PAIR, vec![lver, disk]);
            let s5 = cp.app2_eq(pair_c, cf_eq, d_eq)?;
            cp.trans_chain(&[u, s1, s2, s3, s4, s5])
        };

        // Part A: WAL_RECOVER h prev d_cr vwino = ([rec_v], d_cr)
        let nil_s = mk_nil(cp.arena_mut(), s4k);
        let nil_v = mk_nil(cp.arena_mut(), ver_t);
        let next_s = mk_bv64_add(cp.arena_mut(), b0, b1);
        let wsn_s = {
            let a = cp.arena_mut();
            let zh = a.mk_fvar(0, h_ty);
            let zp = a.mk_fvar(2, d128);
            let zseq = a.mk_fvar(3, u64_t);
            let zd = a.mk_fvar(4, disk);
            let lhs = mk_wal_scan(a, zh, nil_s, zp, zseq, zd);
            let rhs = mk_pair(a, lver, disk, nil_v, zd);
            a.mk_eq_typed(res_ty, lhs, rhs)
        };
        let tail_nil_eq = cp.use_lemma(
            fr.wal_scan_nil,
            wsn_s,
            vec![],
            vec![(0, h_ty, vh), (2, d128, next_p), (3, u64_t, next_s), (4, disk, d_cr)],
        )?;
        let scan_1 = eval_wal_scan_step(cp, nil_s, tail_nil_eq, nil_v, d_cr)?;

        let wr_s = {
            let a = cp.arena_mut();
            let zh = a.mk_fvar(0, h_ty);
            let zp = a.mk_fvar(1, d128);
            let zd = a.mk_fvar(2, disk);
            let zi = a.mk_fvar(3, nat);
            let lhs = mk_wal_recover(a, zh, zp, zd, zi);
            let di = mk_disk_durable_inodes(a, zd);
            let secs = a.mk_app(di, zi);
            let rhs = mk_wal_scan(a, zh, secs, zp, b0, zd);
            a.mk_eq_typed(res_ty, lhs, rhs)
        };
        let u_wr = cp.use_lemma(
            fr.wal_recover_unfold,
            wr_s,
            vec![],
            vec![(0, h_ty, vh), (1, d128, vprev), (2, disk, d_cr), (3, nat, vwino)],
        )?;
        let ws_c = cp.arena_mut().mk_const0(C_WAL_SCAN);
        let r_vh = cp.refl(vh)?;
        let r_vp = cp.refl(vprev)?;
        let r_b0 = cp.refl(b0)?;
        let r_dcr = cp.refl(d_cr)?;
        let wr_mid = cp.app_many_eq(ws_c, &[r_vh, cr_w, r_vp, r_b0, r_dcr])?;
        let part_a = cp.trans_chain(&[u_wr, wr_mid, scan_1])?;

        // Part B: WAL_SCAN h [vsec, vtorn] vprev 0 d_cr = ([rec_v], DISK_LOG_FAULT d_cr EV_WAL_TORN)
        let torn_tail = mk_cons(cp.arena_mut(), s4k, vtorn, nil_s);
        let wsc_s2 = {
            let a = cp.arena_mut();
            let zh = a.mk_fvar(0, h_ty);
            let zp = a.mk_fvar(2, d128);
            let zseq = a.mk_fvar(3, u64_t);
            let zd = a.mk_fvar(4, disk);
            let zhd = a.mk_fvar(11, s4k);
            let ztl = a.mk_fvar(12, ls4k);
            let zv = a.mk_fvar(10, ver_t);
            let cht = mk_cons(a, s4k, zhd, ztl);
            let lhs = mk_wal_scan(a, zh, cht, zp, zseq, zd);
            let v_ep = mk_fst(a, u64_t, p_sb, zv);
            let v_r = mk_snd(a, u64_t, p_sb, zv);
            let v_sq = mk_fst(a, u64_t, bs, v_r);
            let v_pl = mk_snd(a, u64_t, bs, v_r);
            let pre = mk_disk_blk_preimage(a, v_ep, v_sq, zp, v_pl);
            let np = a.mk_app(zh, pre);
            let ns = mk_bv64_add(a, zseq, b1);
            let rec_r = mk_wal_scan(a, zh, ztl, np, ns, zd);
            let rf = mk_fst(a, lver, disk, rec_r);
            let rs = mk_snd(a, lver, disk, rec_r);
            let c_vr = mk_cons(a, ver_t, zv, rf);
            let on_good = mk_pair(a, lver, disk, c_vr, rs);
            let ev_seq = a.mk_const0(C_EV_WAL_SEQ);
            let lf_seq = mk_disk_log_fault(a, zd, ev_seq);
            let on_seq_bad = mk_pair(a, lver, disk, nil_v, lf_seq);
            let eq_sq = a.mk_eq_typed(u64_t, v_sq, zseq);
            let cnd = mk_c_cond(a, res_ty, eq_sq, on_good, on_seq_bad);
            let on_some = mk_lam(a, 10, ver_t, cnd);
            let ev_torn = a.mk_const0(C_EV_WAL_TORN);
            let lf_torn = mk_disk_log_fault(a, zd, ev_torn);
            let on_torn = mk_pair(a, lver, disk, nil_v, lf_torn);
            let raw_hd = mk_sector4k_to_bytes(a, zhd);
            let ver_sec = mk_verify_disk_blk(a, zh, zp, raw_hd);
            let rhs = mk_opt_case(a, ver_t, res_ty, ver_sec, on_torn, on_some);
            a.mk_eq_typed(res_ty, lhs, rhs)
        };
        let u_t = cp.use_lemma(
            fr.wal_scan_cons,
            wsc_s2,
            vec![],
            vec![
                (0, h_ty, vh),
                (2, d128, next_p),
                (3, u64_t, next_s),
                (4, disk, d_cr),
                (11, s4k, vtorn),
                (12, ls4k, nil_s),
            ],
        )?;
        let (_, _, ut_rhs) = cp.arena().dest_eq(u_t.concl)?;
        let (oc2, on_some) = crate::logic::dest_app(cp.arena(), ut_rhs)?;
        let (_, on_torn) = crate::logic::dest_app(cp.arena(), oc2)?;
        let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![ver_t, res_ty]);
        let r_ot = cp.refl(on_torn)?;
        let r_os = cp.refl(on_some)?;
        let t1 = cp.app_many_eq(oc_c, &[h_torn, r_ot, r_os])?;
        let t2 = cp_opt_case_none(cp, na, ver_t, res_ty, on_torn, on_some)?;
        let tail_torn_eq = cp.trans_chain(&[u_t, t1, t2])?;
        let ev_torn = cp.arena_mut().mk_const0(C_EV_WAL_TORN);
        let lf_torn_d = mk_disk_log_fault(cp.arena_mut(), d_cr, ev_torn);
        let part_b = eval_wal_scan_step(cp, torn_tail, tail_torn_eq, nil_v, lf_torn_d)?;

        let both = cp.conj(l, part_a, part_b)?;
        let imp_hon = cp.disch(l, h_hon_tm, both)?;
        let all_sc = cp.forall_intro(l, 7, sc, imp_hon)?;
        cp.disch_many(l, &[h_dw_tm, h_empty_tm, h_ver_tm, h_torn_tm], all_sc)
    })
}

/// Theorem 1: `atomic_write_protocol_durable_on_ack`
/// Given `tmp_name != target_name`, `tmp_ino != old_ino`, clean initial state
/// (`dirty_writes d = []`, `dirty_dirs d = []`), `dir_entries d (dir, tmp_name) = SOME tmp_ino`,
/// `durable_dir d (dir, target_name) = SOME old_ino`, `LIST_NTH (durable_inodes d old_ino) 0 = SOME old_sec`,
/// `VERIFY_DISK_BLK h prev (SECTOR4K_TO_BYTES old_sec) = SOME old_v`, and
/// `VERIFY_DISK_BLK h prev (SECTOR4K_TO_BYTES new_sec) = SOME new_v`:
/// - Before `Acked` (D1, D2, D3, D4): `ATOMIC_WRITE_INV` holds (every honest crash recovers intact `old_v` or intact `new_v`, zero tearing, never missing).
/// - After `Acked` (D5): `DURABLE_ON_ACK` holds (every honest crash recovers exact intact `new_v`).
fn admit_atomic_write_protocol_durable_on_ack(
    core: &mut Core,
    bv: &BvTheoryHashes,
    lc: &ListCombHashes,
    ct: &CoreTypesHashes,
    tr: &TransitionsHashes,
    fr: &FramingHashes,
    pd: &ProtocolDefHashes,
) -> Result<Hash, CombError> {
    let na = &bv.pc.na;
    let nl = &na.nl;
    let l = &nl.logic;
    admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let u32_t = ty_bv32(cp.arena_mut());
        let d128 = ty_digest128(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let s4k = ty_sector4k(cp.arena_mut());
        let opt_ino = ty_option(cp.arena_mut(), nat);
        let opt_s4k = ty_option(cp.arena_mut(), s4k);
        let dk = ty_dir_key(cp.arena_mut());
        let dmap = ty_dir_map(cp.arena_mut());
        let p_ns = ty_pair(cp.arena_mut(), nat, s4k);
        let p_bo = ty_pair(cp.arena_mut(), bs, opt_ino);
        let dw = ty_dirty_write(cp.arena_mut());
        let dwl = ty_list(cp.arena_mut(), dw);
        let dd = ty_dirty_dir(cp.arena_mut());
        let ddl = ty_list(cp.arena_mut(), dd);
        let disk = ty_posix_disk(cp.arena_mut());
        let sc = ty_crash_sched(cp.arena_mut());
        let h_ty = ty_hash_fn(cp.arena_mut());
        let ver_t = ty_verified_blk(cp.arena_mut());
        let opt_v = ty_option(cp.arena_mut(), ver_t);

        let vh = cp.arena_mut().mk_fvar(0, h_ty);
        let vprev = cp.arena_mut().mk_fvar(1, d128);
        let vd = cp.arena_mut().mk_fvar(2, disk);
        let vdir = cp.arena_mut().mk_fvar(3, nat);
        let vtmp = cp.arena_mut().mk_fvar(4, bs);
        let vtar = cp.arena_mut().mk_fvar(5, bs);
        let vtino = cp.arena_mut().mk_fvar(6, nat);
        let voino = cp.arena_mut().mk_fvar(7, nat);
        let vfd = cp.arena_mut().mk_fvar(8, u32_t);
        let vosec = cp.arena_mut().mk_fvar(9, s4k);
        let vnsec = cp.arena_mut().mk_fvar(10, s4k);
        let vov = cp.arena_mut().mk_fvar(11, ver_t);
        let vnv = cp.arena_mut().mk_fvar(12, ver_t);
        let vsc = cp.arena_mut().mk_fvar(13, sc);

        let nz = mk_nat_zero(cp.arena_mut());
        let k_tmp = mk_pair(cp.arena_mut(), nat, bs, vdir, vtmp);
        let k_tar = mk_pair(cp.arena_mut(), nat, bs, vdir, vtar);
        let nil_dw = mk_nil(cp.arena_mut(), dw);
        let nil_dd = mk_nil(cp.arena_mut(), dd);

        let h1_tm = {
            let a = cp.arena_mut();
            let eq = a.mk_eq_typed(bs, vtmp, vtar);
            mk_c_not(a, eq)
        };
        let h2_tm = {
            let a = cp.arena_mut();
            let eq = a.mk_eq_typed(nat, vtino, voino);
            mk_c_not(a, eq)
        };
        let h3_tm = {
            let a = cp.arena_mut();
            let dw_d = mk_disk_dirty_writes(a, vd);
            a.mk_eq_typed(dwl, dw_d, nil_dw)
        };
        let h4_tm = {
            let a = cp.arena_mut();
            let dd_d = mk_disk_dirty_dirs(a, vd);
            a.mk_eq_typed(ddl, dd_d, nil_dd)
        };
        let h5_tm = {
            let a = cp.arena_mut();
            let de = mk_disk_dir_entries(a, vd);
            let lhs = a.mk_app(de, k_tmp);
            let rhs = mk_some(a, nat, vtino);
            a.mk_eq_typed(opt_ino, lhs, rhs)
        };
        let h6_tm = {
            let a = cp.arena_mut();
            let ddir = mk_disk_durable_dir(a, vd);
            let lhs = a.mk_app(ddir, k_tar);
            let rhs = mk_some(a, nat, voino);
            a.mk_eq_typed(opt_ino, lhs, rhs)
        };
        let h7_tm = {
            let a = cp.arena_mut();
            let di = mk_disk_durable_inodes(a, vd);
            let lst = a.mk_app(di, voino);
            let lhs = mk_list_nth(a, s4k, lst, nz);
            let rhs = mk_some(a, s4k, vosec);
            a.mk_eq_typed(opt_s4k, lhs, rhs)
        };
        let h8_tm = {
            let a = cp.arena_mut();
            let raw = mk_sector4k_to_bytes(a, vosec);
            let ver = mk_verify_disk_blk(a, vh, vprev, raw);
            let rhs = mk_some(a, ver_t, vov);
            a.mk_eq_typed(opt_v, ver, rhs)
        };
        let h9_tm = {
            let a = cp.arena_mut();
            let raw = mk_sector4k_to_bytes(a, vnsec);
            let ver = mk_verify_disk_blk(a, vh, vprev, raw);
            let rhs = mk_some(a, ver_t, vnv);
            a.mk_eq_typed(opt_v, ver, rhs)
        };

        let h_tmp_neq_tar = cp.assume(h1_tm);
        let h_tino_neq_oino = cp.assume(h2_tm);
        let h_dw_nil = cp.assume(h3_tm);
        let h_dd_nil = cp.assume(h4_tm);
        let h_de_tmp = cp.assume(h5_tm);
        let h_ddir_tar = cp.assume(h6_tm);
        let h_old_sec = cp.assume(h7_tm);
        let h_ver_old = cp.assume(h8_tm);
        let h_ver_new = cp.assume(h9_tm);

        let d1 = mk_atomic_write_d1(cp.arena_mut(), vd, vtino, vnsec);
        let d2 = mk_atomic_write_d2(cp.arena_mut(), vd, vtino, vnsec);
        let d3 = mk_atomic_write_d3(cp.arena_mut(), vd, vtino, vnsec, vfd);
        let d4 = mk_atomic_write_d4(cp.arena_mut(), vd, vtino, vnsec, vfd, vdir, vtmp, vtar);
        let d5 = mk_atomic_write_d5(cp.arena_mut(), vd, vtino, vnsec, vfd, vdir, vtmp, vtar);

        // Unfold equations for d1..d5
        let u_d1 = {
            let s = {
                let a = cp.arena_mut();
                let zd = a.mk_fvar(0, disk);
                let zi = a.mk_fvar(1, nat);
                let zs = a.mk_fvar(2, s4k);
                let lhs = mk_atomic_write_d1(a, zd, zi, zs);
                let rhs = mk_disk_write_sector(a, zd, zi, nz, zs);
                a.mk_eq_typed(disk, lhs, rhs)
            };
            cp.use_lemma(pd.atomic_write_d1_unfold, s, vec![], vec![(0, disk, vd), (1, nat, vtino), (2, s4k, vnsec)])?
        };
        let u_d2 = {
            let s = {
                let a = cp.arena_mut();
                let zd = a.mk_fvar(0, disk);
                let zi = a.mk_fvar(1, nat);
                let zs = a.mk_fvar(2, s4k);
                let lhs = mk_atomic_write_d2(a, zd, zi, zs);
                let x1 = mk_atomic_write_d1(a, zd, zi, zs);
                let rhs = mk_disk_fsync_file(a, x1, zi);
                a.mk_eq_typed(disk, lhs, rhs)
            };
            cp.use_lemma(pd.atomic_write_d2_unfold, s, vec![], vec![(0, disk, vd), (1, nat, vtino), (2, s4k, vnsec)])?
        };
        let u_d3 = {
            let s = {
                let a = cp.arena_mut();
                let zd = a.mk_fvar(0, disk);
                let zi = a.mk_fvar(1, nat);
                let zs = a.mk_fvar(2, s4k);
                let zf = a.mk_fvar(3, u32_t);
                let lhs = mk_atomic_write_d3(a, zd, zi, zs, zf);
                let x2 = mk_atomic_write_d2(a, zd, zi, zs);
                let rhs = mk_disk_close_fd(a, x2, zf);
                a.mk_eq_typed(disk, lhs, rhs)
            };
            cp.use_lemma(pd.atomic_write_d3_unfold, s, vec![], vec![(0, disk, vd), (1, nat, vtino), (2, s4k, vnsec), (3, u32_t, vfd)])?
        };
        let u_d4 = {
            let s = {
                let a = cp.arena_mut();
                let zd = a.mk_fvar(0, disk);
                let zi = a.mk_fvar(1, nat);
                let zs = a.mk_fvar(2, s4k);
                let zf = a.mk_fvar(3, u32_t);
                let zdr = a.mk_fvar(4, nat);
                let ztm = a.mk_fvar(5, bs);
                let zta = a.mk_fvar(6, bs);
                let lhs = mk_atomic_write_d4(a, zd, zi, zs, zf, zdr, ztm, zta);
                let x3 = mk_atomic_write_d3(a, zd, zi, zs, zf);
                let rhs = mk_disk_rename(a, x3, zdr, ztm, zdr, zta);
                a.mk_eq_typed(disk, lhs, rhs)
            };
            cp.use_lemma(
                pd.atomic_write_d4_unfold,
                s,
                vec![],
                vec![(0, disk, vd), (1, nat, vtino), (2, s4k, vnsec), (3, u32_t, vfd), (4, nat, vdir), (5, bs, vtmp), (6, bs, vtar)],
            )?
        };
        let u_d5 = {
            let s = {
                let a = cp.arena_mut();
                let zd = a.mk_fvar(0, disk);
                let zi = a.mk_fvar(1, nat);
                let zs = a.mk_fvar(2, s4k);
                let zf = a.mk_fvar(3, u32_t);
                let zdr = a.mk_fvar(4, nat);
                let ztm = a.mk_fvar(5, bs);
                let zta = a.mk_fvar(6, bs);
                let lhs = mk_atomic_write_d5(a, zd, zi, zs, zf, zdr, ztm, zta);
                let x4 = mk_atomic_write_d4(a, zd, zi, zs, zf, zdr, ztm, zta);
                let rhs = mk_disk_fsync_dir(a, x4, zdr);
                a.mk_eq_typed(disk, lhs, rhs)
            };
            cp.use_lemma(
                pd.atomic_write_d5_unfold,
                s,
                vec![],
                vec![(0, disk, vd), (1, nat, vtino), (2, s4k, vnsec), (3, u32_t, vfd), (4, nat, vdir), (5, bs, vtmp), (6, bs, vtar)],
            )?
        };

        let di_c = cp.arena_mut().mk_const0(C_DISK_DURABLE_INODES);
        let dw_c = cp.arena_mut().mk_const0(C_DISK_DIRTY_WRITES);
        let de_c = cp.arena_mut().mk_const0(C_DISK_DIR_ENTRIES);
        let ddir_c = cp.arena_mut().mk_const0(C_DISK_DURABLE_DIR);
        let dd_c = cp.arena_mut().mk_const0(C_DISK_DIRTY_DIRS);
        let nth_c = cp.arena_mut().mk_const(crate::godel_switch::C_LIST_NTH, vec![s4k]);

        // Helper: fold `∀ sc. HONEST_DRIVE sc ==> ...` into `ATOMIC_WRITE_INV`
        let fold_aw_inv = |cp: &mut CombProof<'_>, d_tm: TermId, all_sc_th: Step| -> Result<Step, CombError> {
            let aw_s = {
                let a = cp.arena_mut();
                let zh = a.mk_fvar(0, h_ty);
                let zp = a.mk_fvar(1, d128);
                let zd = a.mk_fvar(2, disk);
                let zdr = a.mk_fvar(3, nat);
                let zn = a.mk_fvar(4, bs);
                let zov = a.mk_fvar(5, ver_t);
                let znv = a.mk_fvar(6, ver_t);
                let zsc = a.mk_fvar(7, sc);
                let lhs = mk_atomic_write_inv(a, zh, zp, zd, zdr, zn, zov, znv);
                let hon = mk_honest_drive(a, zsc);
                let cr = mk_crash_step(a, zd, zsc);
                let ld = mk_recovery_load_val(a, zh, zp, cr, zdr, zn);
                let e1 = { let __hb_597 = mk_some(a, ver_t, zov); a.mk_eq_typed(opt_v, ld, __hb_597) };
                let e2 = { let __hb_596 = mk_some(a, ver_t, znv); a.mk_eq_typed(opt_v, ld, __hb_596) };
                let dj = mk_c_or(a, e1, e2);
                let imp = mk_c_imp(a, hon, dj);
                let rhs = mk_c_forall(a, 7, sc, imp);
                a.mk_eq_typed(b, lhs, rhs)
            };
            let u = cp.use_lemma(
                pd.atomic_write_inv_unfold,
                aw_s,
                vec![],
                vec![(0, h_ty, vh), (1, d128, vprev), (2, disk, d_tm), (3, nat, vdir), (4, bs, vtar), (5, ver_t, vov), (6, ver_t, vnv)],
            )?;
            cp.eq_mp_rev(u, all_sc_th)
        };

        // ---- D1 facts ----
        let entry = {
            let a = cp.arena_mut();
            let p_sv = mk_pair(a, nat, s4k, nz, vnsec);
            mk_pair(a, nat, p_ns, vtino, p_sv)
        };
        let single_dw = mk_cons(cp.arena_mut(), dw, entry, nil_dw);
        let d1_di = {
            let a = cp.app_eq(di_c, u_d1)?;
            let b = cp_disk_write_proj(cp, ct, tr, vd, vtino, nz, vnsec, 1, C_DISK_DURABLE_INODES)?;
            cp.trans(a, b)?
        };
        let d1_dw = {
            let a = cp.app_eq(dw_c, u_d1)?;
            let b = cp_disk_write_proj(cp, ct, tr, vd, vtino, nz, vnsec, 2, C_DISK_DIRTY_WRITES)?;
            let app_c = cp.arena_mut().mk_const(C_APPEND, vec![dw]);
            let r_sg = cp.refl(single_dw)?;
            let c = cp.app2_eq(app_c, h_dw_nil, r_sg)?;
            let d = cp_append_nil(cp, nl, dw, single_dw)?;
            cp.trans_chain(&[a, b, c, d])?
        };
        let d1_de = {
            let a = cp.app_eq(de_c, u_d1)?;
            let b = cp_disk_write_proj(cp, ct, tr, vd, vtino, nz, vnsec, 3, C_DISK_DIR_ENTRIES)?;
            cp.trans(a, b)?
        };
        let d1_ddir = {
            let a = cp.app_eq(ddir_c, u_d1)?;
            let b = cp_disk_write_proj(cp, ct, tr, vd, vtino, nz, vnsec, 4, C_DISK_DURABLE_DIR)?;
            cp.trans(a, b)?
        };
        let d1_dd = {
            let a = cp.app_eq(dd_c, u_d1)?;
            let b = cp_disk_write_proj(cp, ct, tr, vd, vtino, nz, vnsec, 5, C_DISK_DIRTY_DIRS)?;
            cp.trans_chain(&[a, b, h_dd_nil])?
        };

        // Prove ATOMIC_WRITE_INV for D1 (recovers old_v)
        let inv_d1 = {
            let h_hon_tm = mk_honest_drive(cp.arena_mut(), vsc);
            let h_hon = cp.assume(h_hon_tm);
            let cr1 = mk_crash_step(cp.arena_mut(), d1, vsc);
            // dirty_writes d1 = [entry] and FST entry = vtino != voino
            let cln_old = {
                let vw = cp.arena_mut().mk_fvar(83, dw);
                let dw_d1 = mk_disk_dirty_writes(cp.arena_mut(), d1);
                let hyp = mk_list_mem(cp.arena_mut(), dw, vw, dw_d1);
                let h = cp.assume(hyp);
                let mem_w = {
                    let a = cp.arena_mut();
                    let mc = a.mk_const(C_LIST_MEM, vec![dw]);
                    a.mk_app(mc, vw)
                };
                let s1 = cp.app_eq(mem_w, d1_dw)?;
                let mc_s = {
                    let a = cp.arena_mut();
                    let tv0 = a.ty_var(0);
                    let l0 = ty_list(a, tv0);
                    let zx = a.mk_fvar(0, tv0);
                    let ze = a.mk_fvar(2, tv0);
                    let zt = a.mk_fvar(3, l0);
                    let cet = mk_cons(a, tv0, ze, zt);
                    let lhs = mk_list_mem(a, tv0, zx, cet);
                    let eq = a.mk_eq_typed(tv0, zx, ze);
                    let mt = mk_list_mem(a, tv0, zx, zt);
                    let rhs = mk_c_or(a, eq, mt);
                    a.mk_eq_typed(b, lhs, rhs)
                };
                let s2 = cp.use_lemma(lc.list_mem_cons, mc_s, vec![(0, dw)], vec![(0, dw, vw), (2, dw, entry), (3, dwl, nil_dw)])?;
                let disj = { let __hb_595 = cp.trans(s1, s2)?; cp.eq_mp(__hb_595, h)? };
                let eq_we = cp.arena_mut().mk_eq_typed(dw, vw, entry);
                let mem_nil = mk_list_mem(cp.arena_mut(), dw, vw, nil_dw);
                let goal = {
                    let a = cp.arena_mut();
                    let f = mk_fst(a, nat, p_ns, vw);
                    let eq = a.mk_eq_typed(nat, f, voino);
                    mk_c_not(a, eq)
                };
                let br1 = {
                    let he = cp.assume(eq_we);
                    let fst_dw = cp.arena_mut().mk_const(crate::logic::C_FST, vec![nat, p_ns]);
                    let f1 = cp.app_eq(fst_dw, he)?;
                    let p_sv = mk_pair(cp.arena_mut(), nat, s4k, nz, vnsec);
                    let f2 = cp.fst_pair(l, nat, p_ns, vtino, p_sv)?;
                    let f_eq = cp.trans(f1, f2)?;
                    let eq_f_o = {
                        let a = cp.arena_mut();
                        let f = mk_fst(a, nat, p_ns, vw);
                        a.mk_eq_typed(nat, f, voino)
                    };
                    let hfo = cp.assume(eq_f_o);
                    let f_eq_s = cp.sym(f_eq)?;
                    let t_eq_o = cp.trans(f_eq_s, hfo)?;
                    let fls = cp.not_elim(l, h_tino_neq_oino, t_eq_o)?;
                    let res = cp.not_intro(l, eq_f_o, fls)?;
                    cp.disch(l, eq_we, res)?
                };
                let br2 = {
                    let hm = cp.assume(mem_nil);
                    let mn_s = {
                        let a = cp.arena_mut();
                        let tv0 = a.ty_var(0);
                        let zx = a.mk_fvar(0, tv0);
                        let n0 = mk_nil(a, tv0);
                        let lhs = mk_list_mem(a, tv0, zx, n0);
                        let cf = mk_c_false(a);
                        a.mk_eq_typed(b, lhs, cf)
                    };
                    let mn = cp.use_lemma(lc.list_mem_nil, mn_s, vec![(0, dw)], vec![(0, dw, vw)])?;
                    let fls = cp.eq_mp(mn, hm)?;
                    let res = cp.false_elim(l, fls, goal)?;
                    cp.disch(l, mem_nil, res)?
                };
                let neq = cp.or_elim(l, disj, br1, br2)?;
                let imp = cp.disch(l, hyp, neq)?;
                cp.forall_intro(l, 83, dw, imp)?
            };
            let cln_dir = cp_clean_dir_of_nil_dd(cp, bv, lc, d1, k_tar, d1_dd)?;
            let dir_eq = {
                let s1 = cp_crash_preserves_clean_dir(cp, bv, tr, d1, vsc, k_tar, cln_dir)?;
                let rk = cp.refl(k_tar)?;
                let s2 = cp.mk_comb(d1_ddir, rk)?;
                cp.trans_chain(&[s1, s2, h_ddir_tar])?
            };
            let sec_eq = {
                let s1 = cp_crash_preserves_clean_inode(cp, bv, tr, d1, vsc, voino, h_hon, cln_old)?;
                let ro = cp.refl(voino)?;
                let s2 = cp.mk_comb(d1_di, ro)?;
                let lst_eq = cp.trans(s1, s2)?;
                let r_nz = cp.refl(nz)?;
                let n1 = cp.app2_eq(nth_c, lst_eq, r_nz)?;
                cp.trans(n1, h_old_sec)?
            };
            let lv = cp_recovery_load_val_some(cp, bv, fr, vh, vprev, cr1, vdir, vtar, voino, vosec, vov, dir_eq, sec_eq, h_ver_old)?;
            let e2_tm = {
                let a = cp.arena_mut();
                let ld = mk_recovery_load_val(a, vh, vprev, cr1, vdir, vtar);
                let sn = mk_some(a, ver_t, vnv);
                a.mk_eq_typed(opt_v, ld, sn)
            };
            let dj = cp.or_intro_l(l, lv, e2_tm)?;
            let imp = cp.disch(l, h_hon_tm, dj)?;
            let all_sc = cp.forall_intro(l, 13, sc, imp)?;
            fold_aw_inv(cp, d1, all_sc)?
        };

        // ---- D2 facts ----
        let d2_di_ims = {
            let a = cp.app_eq(di_c, u_d2)?;
            let b = cp_disk_fsync_file_proj(cp, ct, tr, d1, vtino, 1, C_DISK_DURABLE_INODES)?;
            let is_ino = {
                let ar = cp.arena_mut();
                let vw = ar.mk_fvar(2, dw);
                let f = mk_fst(ar, nat, p_ns, vw);
                let eq = ar.mk_eq_typed(nat, f, vtino);
                mk_lam(ar, 2, dw, eq)
            };
            let flt_c = cp.arena_mut().mk_const(C_LIST_FILTER, vec![dw]);
            let r_ii = cp.refl(is_ino)?;
            let flt_1 = cp.app2_eq(flt_c, r_ii, d1_dw)?;
            let flt_2 = cp_filter_cons(cp, lc, dw, is_ino, entry, nil_dw)?;
            let flt_nil = cp_filter_nil(cp, lc, dw, is_ino)?;
            let b_ii = cp.beta(is_ino, entry)?;
            let p_sv = mk_pair(cp.arena_mut(), nat, s4k, nz, vnsec);
            let f_ent = cp.fst_pair(l, nat, p_ns, vtino, p_sv)?;
            let ii_true = cp.eq_mp_rev(b_ii, f_ent)?;
            let (_, _, flt2_rhs) = cp.arena().dest_eq(flt_2.concl)?;
            let (ca, el) = crate::logic::dest_app(cp.arena(), flt2_rhs)?;
            let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
            let flt_3 = cp_cond_of_true(cp, l, dwl, ii_true, th, el)?;
            let cons_e = {
                let ar = cp.arena_mut();
                let cc = ar.mk_const(C_CONS, vec![dw]);
                ar.mk_app(cc, entry)
            };
            let flt_4 = cp.app_eq(cons_e, flt_nil)?;
            let flt_eq = cp.trans_chain(&[flt_1, flt_2, flt_3, flt_4])?;
            let awl_c = cp.arena_mut().mk_const0(C_APPLY_WRITE_LIST);
            let c = cp.app2_eq(awl_c, d1_di, flt_eq)?;
            let di_vd = mk_disk_durable_inodes(cp.arena_mut(), vd);
            let d = cp_apply_write_list_singleton(cp, tr, di_vd, entry)?;
            cp.trans_chain(&[a, b, c, d])? // durable_inodes d2 = INODE_MAP_SET (durable_inodes vd) entry
        };
        let d2_dw = {
            let a = cp.app_eq(dw_c, u_d2)?;
            let b = cp_disk_fsync_file_proj(cp, ct, tr, d1, vtino, 2, C_DISK_DIRTY_WRITES)?;
            let not_ino = {
                let ar = cp.arena_mut();
                let vw = ar.mk_fvar(2, dw);
                let f = mk_fst(ar, nat, p_ns, vw);
                let eq = ar.mk_eq_typed(nat, f, vtino);
                let neq = mk_c_not(ar, eq);
                mk_lam(ar, 2, dw, neq)
            };
            let flt_c = cp.arena_mut().mk_const(C_LIST_FILTER, vec![dw]);
            let r_ni = cp.refl(not_ino)?;
            let flt_1 = cp.app2_eq(flt_c, r_ni, d1_dw)?;
            let flt_2 = cp_filter_cons(cp, lc, dw, not_ino, entry, nil_dw)?;
            let flt_nil = cp_filter_nil(cp, lc, dw, not_ino)?;
            let b_ni = cp.beta(not_ino, entry)?;
            let p_sv = mk_pair(cp.arena_mut(), nat, s4k, nz, vnsec);
            let f_ent = cp.fst_pair(l, nat, p_ns, vtino, p_sv)?;
            let ni_tm = cp.arena_mut().mk_app(not_ino, entry);
            let h_ni = cp.assume(ni_tm);
            let neg_f = cp.eq_mp(b_ni, h_ni)?;
            let fls = cp.not_elim(l, neg_f, f_ent)?;
            let not_ni = cp.not_intro(l, ni_tm, fls)?;
            let (_, _, flt2_rhs) = cp.arena().dest_eq(flt_2.concl)?;
            let (ca, el) = crate::logic::dest_app(cp.arena(), flt2_rhs)?;
            let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
            let flt_3 = cp_cond_of_false(cp, l, dwl, not_ni, th, el)?;
            cp.trans_chain(&[a, b, flt_1, flt_2, flt_3, flt_nil])? // dirty_writes d2 = []
        };
        let d2_de = {
            let a = cp.app_eq(de_c, u_d2)?;
            let b = cp_disk_fsync_file_proj(cp, ct, tr, d1, vtino, 3, C_DISK_DIR_ENTRIES)?;
            cp.trans_chain(&[a, b, d1_de])?
        };
        let d2_ddir = {
            let a = cp.app_eq(ddir_c, u_d2)?;
            let b = cp_disk_fsync_file_proj(cp, ct, tr, d1, vtino, 4, C_DISK_DURABLE_DIR)?;
            cp.trans_chain(&[a, b, d1_ddir])?
        };
        let d2_dd = {
            let a = cp.app_eq(dd_c, u_d2)?;
            let b = cp_disk_fsync_file_proj(cp, ct, tr, d1, vtino, 5, C_DISK_DIRTY_DIRS)?;
            cp.trans_chain(&[a, b, d1_dd])?
        };

        // durable_inodes d2 voino = durable_inodes vd voino (since voino != vtino)
        let d2_old_sec = {
            let di_vd = mk_disk_durable_inodes(cp.arena_mut(), vd);
            let ro = cp.refl(voino)?;
            let s1 = cp.mk_comb(d2_di_ims, ro)?;
            let ims_s = {
                let a = cp.arena_mut();
                let zm = { let __hb_594 = ty_inode_map(a); a.mk_fvar(0, __hb_594) };
                let zw = a.mk_fvar(1, dw);
                let zj = a.mk_fvar(2, nat);
                let w_ino = mk_fst(a, nat, p_ns, zw);
                let w_rest = mk_snd(a, nat, p_ns, zw);
                let w_idx = mk_fst(a, nat, s4k, w_rest);
                let w_val = mk_snd(a, nat, s4k, w_rest);
                let z0 = mk_sector4k_zero(a);
                let m_j = a.mk_app(zm, zj);
                let updated = mk_list_set_at(a, s4k, z0, w_idx, w_val, m_j);
                let eq = a.mk_eq_typed(nat, zj, w_ino);
                let cnd = { let __hb_593 = ty_list(a, s4k); mk_c_cond(a, __hb_593, eq, updated, m_j) };
                let rhs = mk_lam(a, 2, nat, cnd);
                let lhs = mk_inode_map_set(a, zm, zw);
                let im = ty_inode_map(a);
                a.mk_eq_typed(im, lhs, rhs)
            };
            let u = { let __hb_591 = vec![(0, ty_inode_map(cp.arena_mut()), di_vd), (1, dw, entry)]; cp.use_lemma(tr.inode_map_set_unfold, ims_s, vec![], __hb_591)? };
            let s2 = cp.mk_comb(u, ro)?;
            let (_, _, s2_rhs) = cp.arena().dest_eq(s2.concl)?;
            let (lam_tm, _) = crate::logic::dest_app(cp.arena(), s2_rhs)?;
            let s3 = cp.beta(lam_tm, voino)?;
            let (_, _, s3_rhs) = cp.arena().dest_eq(s3.concl)?;
            let (ca, el) = crate::logic::dest_app(cp.arena(), s3_rhs)?;
            let (ca2, th) = crate::logic::dest_app(cp.arena(), ca)?;
            let (_, cond_tm) = crate::logic::dest_app(cp.arena(), ca2)?;
            let h_eq = cp.assume(cond_tm);
            let p_sv = mk_pair(cp.arena_mut(), nat, s4k, nz, vnsec);
            let f_ent = cp.fst_pair(l, nat, p_ns, vtino, p_sv)?;
            let o_eq_t = cp.trans(h_eq, f_ent)?;
            let t_eq_o = cp.sym(o_eq_t)?;
            let fls = cp.not_elim(l, h_tino_neq_oino, t_eq_o)?;
            let not_c = cp.not_intro(l, cond_tm, fls)?;
            let ls4k = ty_list(cp.arena_mut(), s4k);
            let s4 = cp_cond_of_false(cp, l, ls4k, not_c, th, el)?;
            let lst_eq = cp.trans_chain(&[s1, s2, s3, s4])?;
            let r_nz = cp.refl(nz)?;
            let n1 = cp.app2_eq(nth_c, lst_eq, r_nz)?;
            cp.trans(n1, h_old_sec)?
        };
        // LIST_NTH (durable_inodes d2 vtino) 0 = SOME vnsec
        let d2_new_sec = {
            let di_vd = mk_disk_durable_inodes(cp.arena_mut(), vd);
            let rt = cp.refl(vtino)?;
            let s1 = cp.mk_comb(d2_di_ims, rt)?;
            let (_, nth_eq) = cp_inode_map_set_zero_nth0(cp, bv, lc, tr, di_vd, vtino, vnsec)?;
            let r_nz = cp.refl(nz)?;
            let n1 = cp.app2_eq(nth_c, s1, r_nz)?;
            cp.trans(n1, nth_eq)?
        };

        // Prove ATOMIC_WRITE_INV for D2
        let inv_d2 = {
            let h_hon_tm = mk_honest_drive(cp.arena_mut(), vsc);
            let h_hon = cp.assume(h_hon_tm);
            let cr2 = mk_crash_step(cp.arena_mut(), d2, vsc);
            let cln_old = cp_clean_inode_of_nil_dw(cp, bv, lc, d2, voino, d2_dw)?;
            let cln_dir = cp_clean_dir_of_nil_dd(cp, bv, lc, d2, k_tar, d2_dd)?;
            let dir_eq = {
                let s1 = cp_crash_preserves_clean_dir(cp, bv, tr, d2, vsc, k_tar, cln_dir)?;
                let rk = cp.refl(k_tar)?;
                let s2 = cp.mk_comb(d2_ddir, rk)?;
                cp.trans_chain(&[s1, s2, h_ddir_tar])?
            };
            let sec_eq = {
                let s1 = cp_crash_preserves_clean_inode(cp, bv, tr, d2, vsc, voino, h_hon, cln_old)?;
                let r_nz = cp.refl(nz)?;
                let n1 = cp.app2_eq(nth_c, s1, r_nz)?;
                cp.trans(n1, d2_old_sec)?
            };
            let lv = cp_recovery_load_val_some(cp, bv, fr, vh, vprev, cr2, vdir, vtar, voino, vosec, vov, dir_eq, sec_eq, h_ver_old)?;
            let e2_tm = {
                let a = cp.arena_mut();
                let ld = mk_recovery_load_val(a, vh, vprev, cr2, vdir, vtar);
                let sn = mk_some(a, ver_t, vnv);
                a.mk_eq_typed(opt_v, ld, sn)
            };
            let dj = cp.or_intro_l(l, lv, e2_tm)?;
            let imp = cp.disch(l, h_hon_tm, dj)?;
            let all_sc = cp.forall_intro(l, 13, sc, imp)?;
            fold_aw_inv(cp, d2, all_sc)?
        };

        // ---- D3 facts (close_fd preserves durable_inodes, dirty_writes, dir_entries, durable_dir, dirty_dirs) ----
        let d3_di = {
            let a = cp.app_eq(di_c, u_d3)?;
            let b = cp_disk_close_fd_proj(cp, ct, tr, d2, vfd, 1, C_DISK_DURABLE_INODES)?;
            cp.trans(a, b)? // durable_inodes d3 = durable_inodes d2
        };
        let d3_dw = {
            let a = cp.app_eq(dw_c, u_d3)?;
            let b = cp_disk_close_fd_proj(cp, ct, tr, d2, vfd, 2, C_DISK_DIRTY_WRITES)?;
            cp.trans_chain(&[a, b, d2_dw])?
        };
        let d3_de = {
            let a = cp.app_eq(de_c, u_d3)?;
            let b = cp_disk_close_fd_proj(cp, ct, tr, d2, vfd, 3, C_DISK_DIR_ENTRIES)?;
            cp.trans_chain(&[a, b, d2_de])?
        };
        let d3_ddir = {
            let a = cp.app_eq(ddir_c, u_d3)?;
            let b = cp_disk_close_fd_proj(cp, ct, tr, d2, vfd, 4, C_DISK_DURABLE_DIR)?;
            cp.trans_chain(&[a, b, d2_ddir])?
        };
        let d3_dd = {
            let a = cp.app_eq(dd_c, u_d3)?;
            let b = cp_disk_close_fd_proj(cp, ct, tr, d2, vfd, 5, C_DISK_DIRTY_DIRS)?;
            cp.trans_chain(&[a, b, d2_dd])?
        };

        // Prove ATOMIC_WRITE_INV for D3
        let inv_d3 = {
            let h_hon_tm = mk_honest_drive(cp.arena_mut(), vsc);
            let h_hon = cp.assume(h_hon_tm);
            let cr3 = mk_crash_step(cp.arena_mut(), d3, vsc);
            let cln_old = cp_clean_inode_of_nil_dw(cp, bv, lc, d3, voino, d3_dw)?;
            let cln_dir = cp_clean_dir_of_nil_dd(cp, bv, lc, d3, k_tar, d3_dd)?;
            let dir_eq = {
                let s1 = cp_crash_preserves_clean_dir(cp, bv, tr, d3, vsc, k_tar, cln_dir)?;
                let rk = cp.refl(k_tar)?;
                let s2 = cp.mk_comb(d3_ddir, rk)?;
                cp.trans_chain(&[s1, s2, h_ddir_tar])?
            };
            let sec_eq = {
                let s1 = cp_crash_preserves_clean_inode(cp, bv, tr, d3, vsc, voino, h_hon, cln_old)?;
                let ro = cp.refl(voino)?;
                let s2 = cp.mk_comb(d3_di, ro)?;
                let lst_eq = cp.trans(s1, s2)?;
                let r_nz = cp.refl(nz)?;
                let n1 = cp.app2_eq(nth_c, lst_eq, r_nz)?;
                cp.trans(n1, d2_old_sec)?
            };
            let lv = cp_recovery_load_val_some(cp, bv, fr, vh, vprev, cr3, vdir, vtar, voino, vosec, vov, dir_eq, sec_eq, h_ver_old)?;
            let e2_tm = {
                let a = cp.arena_mut();
                let ld = mk_recovery_load_val(a, vh, vprev, cr3, vdir, vtar);
                let sn = mk_some(a, ver_t, vnv);
                a.mk_eq_typed(opt_v, ld, sn)
            };
            let dj = cp.or_intro_l(l, lv, e2_tm)?;
            let imp = cp.disch(l, h_hon_tm, dj)?;
            let all_sc = cp.forall_intro(l, 13, sc, imp)?;
            fold_aw_inv(cp, d3, all_sc)?
        };

        // ---- D4 facts (rename: durable_inodes = d2, dirty_writes = [], durable_dir = vd, dirty_dirs = [e_tar, e_tmp]) ----
        let d4_di = {
            let a = cp.app_eq(di_c, u_d4)?;
            let b = cp_disk_rename_proj(cp, ct, tr, d3, vdir, vtmp, vdir, vtar, 1, C_DISK_DURABLE_INODES)?;
            cp.trans_chain(&[a, b, d3_di])?
        };
        let d4_dw = {
            let a = cp.app_eq(dw_c, u_d4)?;
            let b = cp_disk_rename_proj(cp, ct, tr, d3, vdir, vtmp, vdir, vtar, 2, C_DISK_DIRTY_WRITES)?;
            cp.trans_chain(&[a, b, d3_dw])?
        };
        let d4_ddir = {
            let a = cp.app_eq(ddir_c, u_d4)?;
            let b = cp_disk_rename_proj(cp, ct, tr, d3, vdir, vtmp, vdir, vtar, 4, C_DISK_DURABLE_DIR)?;
            cp.trans_chain(&[a, b, d3_ddir])?
        };
        let some_tino = mk_some(cp.arena_mut(), nat, vtino);
        let none_ino = mk_none(cp.arena_mut(), nat);
        let e_tar = {
            let a = cp.arena_mut();
            let p1 = mk_pair(a, bs, opt_ino, vtar, some_tino);
            mk_pair(a, nat, p_bo, vdir, p1)
        };
        let e_tmp = {
            let a = cp.arena_mut();
            let p1 = mk_pair(a, bs, opt_ino, vtmp, none_ino);
            mk_pair(a, nat, p_bo, vdir, p1)
        };
        let two_dd = {
            let a = cp.arena_mut();
            let c1 = mk_cons(a, dd, e_tmp, nil_dd);
            mk_cons(a, dd, e_tar, c1)
        };
        let d4_dd = {
            let a = cp.app_eq(dd_c, u_d4)?;
            let b = cp_disk_rename_proj(cp, ct, tr, d3, vdir, vtmp, vdir, vtar, 5, C_DISK_DIRTY_DIRS)?;
            // Rewrite src = dir_entries d3 (vdir, vtmp) = SOME vtino
            let r_kt = cp.refl(k_tmp)?;
            let src_eq = { let __hb_590 = cp.mk_comb(d3_de, r_kt)?; cp.trans(__hb_590, h_de_tmp)? };
            let p_bo_c = cp.arena_mut().mk_const(C_PAIR, vec![bs, opt_ino]);
            let p_nbo_c = cp.arena_mut().mk_const(C_PAIR, vec![nat, p_bo]);
            let r_vtar = cp.refl(vtar)?;
            let r_vdir = cp.refl(vdir)?;
            let e_tar_eq = { let __hb_589 = cp.app2_eq(p_bo_c, r_vtar, src_eq)?; cp.app2_eq(p_nbo_c, r_vdir, __hb_589)? };
            let cons_dd = cp.arena_mut().mk_const(C_CONS, vec![dd]);
            let c_tmp = mk_cons(cp.arena_mut(), dd, e_tmp, nil_dd);
            let r_ctmp = cp.refl(c_tmp)?;
            let two_eq = cp.app2_eq(cons_dd, e_tar_eq, r_ctmp)?;
            let app_dd = cp.arena_mut().mk_const(C_APPEND, vec![dd]);
            let c = cp.app2_eq(app_dd, d3_dd, two_eq)?;
            let d = cp_append_nil(cp, nl, dd, two_dd)?;
            cp.trans_chain(&[a, b, c, d])? // dirty_dirs d4 = [e_tar, e_tmp]
        };

        // Helper: `¬((vdir, vtmp) = (vdir, vtar))`
        let k_tmp_neq_tar = {
            let eq_k = cp.arena_mut().mk_eq_typed(dk, k_tmp, k_tar);
            let h = cp.assume(eq_k);
            let snd_k = cp.arena_mut().mk_const(crate::logic::C_SND, vec![nat, bs]);
            let s1 = cp.app_eq(snd_k, h)?;
            let s_l = cp.snd_pair(l, nat, bs, vdir, vtmp)?;
            let s_r = cp.snd_pair(l, nat, bs, vdir, vtar)?;
            let s_l_s = cp.sym(s_l)?;
            let eq_names = cp.trans_chain(&[s_l_s, s1, s_r])?;
            let fls = cp.not_elim(l, h_tmp_neq_tar, eq_names)?;
            cp.not_intro(l, eq_k, fls)?
        };

        // Prove ATOMIC_WRITE_INV for D4 (using apply_dir_list_binary_choice!)
        let inv_d4 = {
            let h_hon_tm = mk_honest_drive(cp.arena_mut(), vsc);
            let h_hon = cp.assume(h_hon_tm);
            let cr4 = mk_crash_step(cp.arena_mut(), d4, vsc);
            // Both voino and vtino are clean in d4 (dirty_writes d4 = [])
            let cln_old = cp_clean_inode_of_nil_dw(cp, bv, lc, d4, voino, d4_dw)?;
            let cln_new = cp_clean_inode_of_nil_dw(cp, bv, lc, d4, vtino, d4_dw)?;
            let cr4_old_sec = {
                let s1 = cp_crash_preserves_clean_inode(cp, bv, tr, d4, vsc, voino, h_hon, cln_old)?;
                let ro = cp.refl(voino)?;
                let s2 = cp.mk_comb(d4_di, ro)?;
                let lst_eq = cp.trans(s1, s2)?;
                let r_nz = cp.refl(nz)?;
                let n1 = cp.app2_eq(nth_c, lst_eq, r_nz)?;
                cp.trans(n1, d2_old_sec)?
            };
            let cr4_new_sec = {
                let s1 = cp_crash_preserves_clean_inode(cp, bv, tr, d4, vsc, vtino, h_hon, cln_new)?;
                let rt = cp.refl(vtino)?;
                let s2 = cp.mk_comb(d4_di, rt)?;
                let lst_eq = cp.trans(s1, s2)?;
                let r_nz = cp.refl(nz)?;
                let n1 = cp.app2_eq(nth_c, lst_eq, r_nz)?;
                cp.trans(n1, d2_new_sec)?
            };

            // Unfold durable_dir (crash_step d4 vsc) = APPLY_DIR_LIST (durable_dir d4) d_dirs
            let in_dd = {
                let a = cp.arena_mut();
                let ve = a.mk_fvar(4, dd);
                let dd_d4 = mk_disk_dirty_dirs(a, d4);
                let m = mk_list_mem(a, dd, ve, dd_d4);
                mk_lam(a, 4, dd, m)
            };
            let d_dirs = {
                let a = cp.arena_mut();
                let sd = mk_sched_dirs(a, vsc);
                mk_list_filter(a, dd, in_dd, sd)
            };
            let cr4_ddir_eq = {
                let fdt = ty_fd_target(cp.arena_mut());
                let build_cs_vals = |a: &mut HolArena, zd: TermId, zs: TermId| -> [TermId; 8] {
                    let vw = a.mk_fvar(3, dw);
                    let ve = a.mk_fvar(4, dd);
                    let dw_zd = mk_disk_dirty_writes(a, zd);
                    let idw = { let __hb_588 = mk_list_mem(a, dw, vw, dw_zd); mk_lam(a, 3, dw, __hb_588) };
                    let sw = mk_sched_writes(a, zs);
                    let fw = mk_list_filter(a, dw, idw, sw);
                    let di1 = { let __hb_587 = mk_disk_durable_inodes(a, zd); mk_apply_crash_writes(a, zs, __hb_587, fw) };
                    let di2 = mk_apply_lying_corrupt(a, zs, di1);
                    let dd_zd = mk_disk_dirty_dirs(a, zd);
                    let idd = { let __hb_586 = mk_list_mem(a, dd, ve, dd_zd); mk_lam(a, 4, dd, __hb_586) };
                    let sd = mk_sched_dirs(a, zs);
                    let dds = mk_list_filter(a, dd, idd, sd);
                    let dd1 = { let __hb_585 = mk_disk_durable_dir(a, zd); mk_apply_dir_list(a, __hb_585, dds) };
                    let efds = { let __hb_584 = mk_none(a, fdt); a.mk_abs(u32_t, __hb_584) };
                    [di2, di2, nil_dw, dd1, dd1, nil_dd, efds, mk_disk_fault_log(a, zd)]
                };
                let cs_s = {
                    let a = cp.arena_mut();
                    let zd = a.mk_fvar(0, disk);
                    let zs = a.mk_fvar(1, sc);
                    let vs = build_cs_vals(a, zd, zs);
                    let rhs = mk_posix_disk(a, vs[0], vs[1], vs[2], vs[3], vs[4], vs[5], vs[6], vs[7]);
                    let lhs = mk_crash_step(a, zd, zs);
                    a.mk_eq_typed(disk, lhs, rhs)
                };
                let u = cp.use_lemma(tr.crash_step_unfold, cs_s, vec![], vec![(0, disk, d4), (1, sc, vsc)])?;
                let s1 = cp.app_eq(ddir_c, u)?;
                let vals = build_cs_vals(cp.arena_mut(), d4, vsc);
                let ftys = disk_field_tys(cp.arena_mut());
                let s2 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 4, C_MK_POSIX_DISK, C_DISK_DURABLE_DIR, &ftys, &vals)?;
                cp.trans(s1, s2)?
            };

            // Every element e in d_dirs with ekey e = k_tar has eval e = SOME vtino!
            let bin_hyp = {
                let ve = cp.arena_mut().mk_fvar(84, dd);
                let m_e = mk_list_mem(cp.arena_mut(), dd, ve, d_dirs);
                let ek = {
                    let a = cp.arena_mut();
                    let d0 = mk_fst(a, nat, p_bo, ve);
                    let r0 = mk_snd(a, nat, p_bo, ve);
                    let n0 = mk_fst(a, bs, opt_ino, r0);
                    mk_pair(a, nat, bs, d0, n0)
                };
                let ev = {
                    let a = cp.arena_mut();
                    let r0 = mk_snd(a, nat, p_bo, ve);
                    mk_snd(a, bs, opt_ino, r0)
                };
                let eq_k = cp.arena_mut().mk_eq_typed(dk, ek, k_tar);
                let eq_v = cp.arena_mut().mk_eq_typed(opt_ino, ev, some_tino);
                let hm = cp.assume(m_e);
                let hk = cp.assume(eq_k);
                // From m_e: MEM ve (dirty_dirs d4) = MEM ve [e_tar, e_tmp]
                let fm_s = {
                    let a = cp.arena_mut();
                    let tv0 = a.ty_var(0);
                    let l0 = ty_list(a, tv0);
                    let pty = a.ty_fun(tv0, b);
                    let zp = a.mk_fvar(0, pty);
                    let zx = a.mk_fvar(1, tv0);
                    let zxs = a.mk_fvar(2, l0);
                    let fl = mk_list_filter(a, tv0, zp, zxs);
                    let lhs = mk_list_mem(a, tv0, zx, fl);
                    let pzx = a.mk_app(zp, zx);
                    let mzx = mk_list_mem(a, tv0, zx, zxs);
                    let rhs = mk_c_and(a, pzx, mzx);
                    a.mk_eq_typed(b, lhs, rhs)
                };
                let pty_dd = cp.arena_mut().ty_fun(dd, b);
                let sd_sc = mk_sched_dirs(cp.arena_mut(), vsc);
                let fm = cp.use_lemma(lc.list_filter_mem, fm_s, vec![(0, dd)], vec![(0, pty_dd, in_dd), (1, dd, ve), (2, ddl, sd_sc)])?;
                let in_e = { let __hb_583 = cp.eq_mp(fm, hm)?; cp.conj_l(l, __hb_583)? };
                let b_e = cp.beta(in_dd, ve)?;
                let m_d4 = cp.eq_mp(b_e, in_e)?;
                let mem_e = {
                    let a = cp.arena_mut();
                    let mc = a.mk_const(C_LIST_MEM, vec![dd]);
                    a.mk_app(mc, ve)
                };
                let m_two = { let __hb_582 = cp.app_eq(mem_e, d4_dd)?; cp.eq_mp(__hb_582, m_d4)? };
                let mc_s = {
                    let a = cp.arena_mut();
                    let tv0 = a.ty_var(0);
                    let l0 = ty_list(a, tv0);
                    let zx = a.mk_fvar(0, tv0);
                    let ze = a.mk_fvar(2, tv0);
                    let zt = a.mk_fvar(3, l0);
                    let cet = mk_cons(a, tv0, ze, zt);
                    let lhs = mk_list_mem(a, tv0, zx, cet);
                    let eq = a.mk_eq_typed(tv0, zx, ze);
                    let mt = mk_list_mem(a, tv0, zx, zt);
                    let rhs = mk_c_or(a, eq, mt);
                    a.mk_eq_typed(b, lhs, rhs)
                };
                let c_tmp = mk_cons(cp.arena_mut(), dd, e_tmp, nil_dd);
                let mc1 = cp.use_lemma(lc.list_mem_cons, mc_s, vec![(0, dd)], vec![(0, dd, ve), (2, dd, e_tar), (3, ddl, c_tmp)])?;
                let dj1 = cp.eq_mp(mc1, m_two)?;
                let eq_etar = cp.arena_mut().mk_eq_typed(dd, ve, e_tar);
                let m_ctmp = mk_list_mem(cp.arena_mut(), dd, ve, c_tmp);
                let br_tar = {
                    let he = cp.assume(eq_etar);
                    let snd_dd = cp.arena_mut().mk_const(crate::logic::C_SND, vec![nat, p_bo]);
                    let snd_bo = cp.arena_mut().mk_const(crate::logic::C_SND, vec![bs, opt_ino]);
                    let r1 = cp.app_eq(snd_dd, he)?;
                    let p_tar = mk_pair(cp.arena_mut(), bs, opt_ino, vtar, some_tino);
                    let r2 = cp.snd_pair(l, nat, p_bo, vdir, p_tar)?;
                    let r12 = cp.trans(r1, r2)?;
                    let v1 = cp.app_eq(snd_bo, r12)?;
                    let v2 = cp.snd_pair(l, bs, opt_ino, vtar, some_tino)?;
                    let res = cp.trans(v1, v2)?;
                    cp.disch(l, eq_etar, res)?
                };
                let br_rest = {
                    let hmt = cp.assume(m_ctmp);
                    let mc2 = cp.use_lemma(lc.list_mem_cons, mc_s, vec![(0, dd)], vec![(0, dd, ve), (2, dd, e_tmp), (3, ddl, nil_dd)])?;
                    let dj2 = cp.eq_mp(mc2, hmt)?;
                    let eq_etmp = cp.arena_mut().mk_eq_typed(dd, ve, e_tmp);
                    let m_nil = mk_list_mem(cp.arena_mut(), dd, ve, nil_dd);
                    let b_tmp = {
                        let he = cp.assume(eq_etmp);
                        let fst_dd = cp.arena_mut().mk_const(crate::logic::C_FST, vec![nat, p_bo]);
                        let snd_dd = cp.arena_mut().mk_const(crate::logic::C_SND, vec![nat, p_bo]);
                        let fst_bo = cp.arena_mut().mk_const(crate::logic::C_FST, vec![bs, opt_ino]);
                        let p_tmp = mk_pair(cp.arena_mut(), bs, opt_ino, vtmp, none_ino);
                        let d1 = { let __hb_580 = cp.app_eq(fst_dd, he)?; let __hb_581 = cp.fst_pair(l, nat, p_bo, vdir, p_tmp)?; cp.trans(__hb_580, __hb_581)? };
                        let r12 = { let __hb_578 = cp.app_eq(snd_dd, he)?; let __hb_579 = cp.snd_pair(l, nat, p_bo, vdir, p_tmp)?; cp.trans(__hb_578, __hb_579)? };
                        let n1 = { let __hb_576 = cp.app_eq(fst_bo, r12)?; let __hb_577 = cp.fst_pair(l, bs, opt_ino, vtmp, none_ino)?; cp.trans(__hb_576, __hb_577)? };
                        let pair_nb = cp.arena_mut().mk_const(C_PAIR, vec![nat, bs]);
                        let ek_eq = cp.app2_eq(pair_nb, d1, n1)?; // ek = k_tmp
                        let ek_eq_s = cp.sym(ek_eq)?;
                        let kt_eq_ktar = cp.trans(ek_eq_s, hk)?;
                        let fls = cp.not_elim(l, k_tmp_neq_tar, kt_eq_ktar)?;
                        let res = cp.false_elim(l, fls, eq_v)?;
                        cp.disch(l, eq_etmp, res)?
                    };
                    let b_nil = {
                        let hmn = cp.assume(m_nil);
                        let mn_s = {
                            let a = cp.arena_mut();
                            let tv0 = a.ty_var(0);
                            let zx = a.mk_fvar(0, tv0);
                            let n0 = mk_nil(a, tv0);
                            let lhs = mk_list_mem(a, tv0, zx, n0);
                            let cf = mk_c_false(a);
                            a.mk_eq_typed(b, lhs, cf)
                        };
                        let mn = cp.use_lemma(lc.list_mem_nil, mn_s, vec![(0, dd)], vec![(0, dd, ve)])?;
                        let fls = cp.eq_mp(mn, hmn)?;
                        let res = cp.false_elim(l, fls, eq_v)?;
                        cp.disch(l, m_nil, res)?
                    };
                    let res = cp.or_elim(l, dj2, b_tmp, b_nil)?;
                    cp.disch(l, m_ctmp, res)?
                };
                let res = cp.or_elim(l, dj1, br_tar, br_rest)?;
                let i1 = cp.disch(l, eq_k, res)?;
                let i2 = cp.disch(l, m_e, i1)?;
                cp.forall_intro(l, 84, dd, i2)?
            };

            let adbc_s = {
                let a = cp.arena_mut();
                let zds = a.mk_fvar(0, ddl);
                let zdm = a.mk_fvar(1, dmap);
                let zk = a.mk_fvar(2, dk);
                let znew = a.mk_fvar(3, opt_ino);
                let ze = a.mk_fvar(4, dd);
                let m = mk_list_mem(a, dd, ze, zds);
                let d0 = mk_fst(a, nat, p_bo, ze);
                let r0 = mk_snd(a, nat, p_bo, ze);
                let n0 = mk_fst(a, bs, opt_ino, r0);
                let ek = mk_pair(a, nat, bs, d0, n0);
                let ev = mk_snd(a, bs, opt_ino, r0);
                let eq_k = a.mk_eq_typed(dk, ek, zk);
                let eq_v = a.mk_eq_typed(opt_ino, ev, znew);
                let hyp = { let __hb_575 = { let __hb_324 = mk_c_imp(a, eq_k, eq_v); mk_c_imp(a, m, __hb_324) }; mk_c_forall(a, 4, dd, __hb_575) };
                let applied = mk_apply_dir_list(a, zdm, zds);
                let lhs = a.mk_app(applied, zk);
                let e1 = { let __hb_574 = a.mk_app(zdm, zk); a.mk_eq_typed(opt_ino, lhs, __hb_574) };
                let e2 = a.mk_eq_typed(opt_ino, lhs, znew);
                let g = mk_c_or(a, e1, e2);
                mk_c_imp(a, hyp, g)
            };
            let ddir_d4 = mk_disk_durable_dir(cp.arena_mut(), d4);
            let adbc = cp.use_lemma(
                tr.apply_dir_list_binary_choice,
                adbc_s,
                vec![],
                vec![(0, ddl, d_dirs), (1, dmap, ddir_d4), (2, dk, k_tar), (3, opt_ino, some_tino)],
            )?;
            let choice = cp.mp(l, adbc, bin_hyp)?;
            let rk = cp.refl(k_tar)?;
            let lhs_eq = cp.mk_comb(cr4_ddir_eq, rk)?; // durable_dir cr4 k_tar = APPLY_DIR_LIST (ddir d4) d_dirs k_tar
            let ddir_d4_tar = { let __hb_573 = cp.mk_comb(d4_ddir, rk)?; cp.trans(__hb_573, h_ddir_tar)? }; // ddir d4 k_tar = SOME voino

            let (c1_tm, c2_tm) = {
                let a = cp.arena_mut();
                let applied = mk_apply_dir_list(a, ddir_d4, d_dirs);
                let lhs = a.mk_app(applied, k_tar);
                let e1 = { let __hb_572 = a.mk_app(ddir_d4, k_tar); a.mk_eq_typed(opt_ino, lhs, __hb_572) };
                let e2 = a.mk_eq_typed(opt_ino, lhs, some_tino);
                (e1, e2)
            };
            let (g1_tm, g2_tm) = {
                let a = cp.arena_mut();
                let ld = mk_recovery_load_val(a, vh, vprev, cr4, vdir, vtar);
                let e1 = { let __hb_571 = mk_some(a, ver_t, vov); a.mk_eq_typed(opt_v, ld, __hb_571) };
                let e2 = { let __hb_570 = mk_some(a, ver_t, vnv); a.mk_eq_typed(opt_v, ld, __hb_570) };
                (e1, e2)
            };
            let br1 = {
                let h1 = cp.assume(c1_tm);
                let dir_eq = cp.trans_chain(&[lhs_eq, h1, ddir_d4_tar])?;
                let lv = cp_recovery_load_val_some(cp, bv, fr, vh, vprev, cr4, vdir, vtar, voino, vosec, vov, dir_eq, cr4_old_sec, h_ver_old)?;
                let dj = cp.or_intro_l(l, lv, g2_tm)?;
                cp.disch(l, c1_tm, dj)?
            };
            let br2 = {
                let h2 = cp.assume(c2_tm);
                let dir_eq = cp.trans(lhs_eq, h2)?;
                let lv = cp_recovery_load_val_some(cp, bv, fr, vh, vprev, cr4, vdir, vtar, vtino, vnsec, vnv, dir_eq, cr4_new_sec, h_ver_new)?;
                let dj = cp.or_intro_r(l, g1_tm, lv)?;
                cp.disch(l, c2_tm, dj)?
            };
            let dj = cp.or_elim(l, choice, br1, br2)?;
            let imp = cp.disch(l, h_hon_tm, dj)?;
            let all_sc = cp.forall_intro(l, 13, sc, imp)?;
            fold_aw_inv(cp, d4, all_sc)?
        };

        // ---- D5 facts (fsync_dir commits [e_tar, e_tmp] into durable_dir, clears dirty_dirs) ----
        let d5_di = {
            let a = cp.app_eq(di_c, u_d5)?;
            let b = cp_disk_fsync_dir_proj(cp, ct, tr, d4, vdir, 1, C_DISK_DURABLE_INODES)?;
            cp.trans_chain(&[a, b, d4_di])?
        };
        let d5_dw = {
            let a = cp.app_eq(dw_c, u_d5)?;
            let b = cp_disk_fsync_dir_proj(cp, ct, tr, d4, vdir, 2, C_DISK_DIRTY_WRITES)?;
            cp.trans_chain(&[a, b, d4_dw])?
        };
        let is_dir = {
            let a = cp.arena_mut();
            let ve = a.mk_fvar(2, dd);
            let f = mk_fst(a, nat, p_bo, ve);
            let eq = a.mk_eq_typed(nat, f, vdir);
            mk_lam(a, 2, dd, eq)
        };
        let not_dir = {
            let a = cp.arena_mut();
            let ve = a.mk_fvar(2, dd);
            let f = mk_fst(a, nat, p_bo, ve);
            let eq = a.mk_eq_typed(nat, f, vdir);
            let neq = mk_c_not(a, eq);
            mk_lam(a, 2, dd, neq)
        };
        let p_tar = mk_pair(cp.arena_mut(), bs, opt_ino, vtar, some_tino);
        let p_tmp = mk_pair(cp.arena_mut(), bs, opt_ino, vtmp, none_ino);
        let f_etar = cp.fst_pair(l, nat, p_bo, vdir, p_tar)?;
        let f_etmp = cp.fst_pair(l, nat, p_bo, vdir, p_tmp)?;
        let c_tmp = mk_cons(cp.arena_mut(), dd, e_tmp, nil_dd);
        let flt_dd_c = cp.arena_mut().mk_const(C_LIST_FILTER, vec![dd]);
        let cons_dd_c = cp.arena_mut().mk_const(C_CONS, vec![dd]);

        // filter is_dir (dirty_dirs d4) = [e_tar, e_tmp]
        let flt_is_dir = {
            let r_id = cp.refl(is_dir)?;
            let s1 = cp.app2_eq(flt_dd_c, r_id, d4_dd)?;
            let s2 = cp_filter_cons(cp, lc, dd, is_dir, e_tar, c_tmp)?;
            let b1 = cp.beta(is_dir, e_tar)?;
            let t1 = cp.eq_mp_rev(b1, f_etar)?;
            let (_, _, s2_rhs) = cp.arena().dest_eq(s2.concl)?;
            let (ca, el) = crate::logic::dest_app(cp.arena(), s2_rhs)?;
            let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
            let s3 = cp_cond_of_true(cp, l, ddl, t1, th, el)?;
            let s4a = cp_filter_cons(cp, lc, dd, is_dir, e_tmp, nil_dd)?;
            let b2 = cp.beta(is_dir, e_tmp)?;
            let t2 = cp.eq_mp_rev(b2, f_etmp)?;
            let (_, _, s4a_rhs) = cp.arena().dest_eq(s4a.concl)?;
            let (ca2, el2) = crate::logic::dest_app(cp.arena(), s4a_rhs)?;
            let (_, th2) = crate::logic::dest_app(cp.arena(), ca2)?;
            let s4b = cp_cond_of_true(cp, l, ddl, t2, th2, el2)?;
            let fnil = cp_filter_nil(cp, lc, dd, is_dir)?;
            let cons_etmp = cp.arena_mut().mk_app(cons_dd_c, e_tmp);
            let s4c = cp.app_eq(cons_etmp, fnil)?;
            let s4 = cp.trans_chain(&[s4a, s4b, s4c])?;
            let cons_etar = cp.arena_mut().mk_app(cons_dd_c, e_tar);
            let s5 = cp.app_eq(cons_etar, s4)?;
            cp.trans_chain(&[s1, s2, s3, s5])?
        };
        // dirty_dirs d5 = filter not_dir (dirty_dirs d4) = []
        let d5_dd = {
            let a = cp.app_eq(dd_c, u_d5)?;
            let b = cp_disk_fsync_dir_proj(cp, ct, tr, d4, vdir, 5, C_DISK_DIRTY_DIRS)?;
            let r_nd = cp.refl(not_dir)?;
            let s1 = cp.app2_eq(flt_dd_c, r_nd, d4_dd)?;
            let s2 = cp_filter_cons(cp, lc, dd, not_dir, e_tar, c_tmp)?;
            let b1 = cp.beta(not_dir, e_tar)?;
            let nd_tar = cp.arena_mut().mk_app(not_dir, e_tar);
            let h1 = cp.assume(nd_tar);
            let fls1 = { let __hb_569 = cp.eq_mp(b1, h1)?; cp.not_elim(l, __hb_569, f_etar)? };
            let f1 = cp.not_intro(l, nd_tar, fls1)?;
            let (_, _, s2_rhs) = cp.arena().dest_eq(s2.concl)?;
            let (ca, el) = crate::logic::dest_app(cp.arena(), s2_rhs)?;
            let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
            let s3 = cp_cond_of_false(cp, l, ddl, f1, th, el)?;
            let s4 = cp_filter_cons(cp, lc, dd, not_dir, e_tmp, nil_dd)?;
            let b2 = cp.beta(not_dir, e_tmp)?;
            let nd_tmp = cp.arena_mut().mk_app(not_dir, e_tmp);
            let h2 = cp.assume(nd_tmp);
            let fls2 = { let __hb_568 = cp.eq_mp(b2, h2)?; cp.not_elim(l, __hb_568, f_etmp)? };
            let f2 = cp.not_intro(l, nd_tmp, fls2)?;
            let (_, _, s4_rhs) = cp.arena().dest_eq(s4.concl)?;
            let (ca2, el2) = crate::logic::dest_app(cp.arena(), s4_rhs)?;
            let (_, th2) = crate::logic::dest_app(cp.arena(), ca2)?;
            let s5 = cp_cond_of_false(cp, l, ddl, f2, th2, el2)?;
            let fnil = cp_filter_nil(cp, lc, dd, not_dir)?;
            cp.trans_chain(&[a, b, s1, s2, s3, s4, s5, fnil])?
        };
        // durable_dir d5 k_tar = SOME vtino
        let d5_ddir_tar = {
            let a = cp.app_eq(ddir_c, u_d5)?;
            let b = cp_disk_fsync_dir_proj(cp, ct, tr, d4, vdir, 4, C_DISK_DURABLE_DIR)?;
            let adl_c = cp.arena_mut().mk_const0(C_APPLY_DIR_LIST);
            let ddir_d4 = mk_disk_durable_dir(cp.arena_mut(), d4);
            let r_dm = cp.refl(ddir_d4)?;
            let c = cp.app2_eq(adl_c, r_dm, flt_is_dir)?;
            // APPLY_DIR_LIST ddir_d4 [e_tar, e_tmp] k_tar = SOME vtino
            let adc_s = {
                let ar = cp.arena_mut();
                let zdm = ar.mk_fvar(0, dmap);
                let zh = ar.mk_fvar(2, dd);
                let zt = ar.mk_fvar(3, ddl);
                let cht = mk_cons(ar, dd, zh, zt);
                let lhs = mk_apply_dir_list(ar, zdm, cht);
                let zk = ar.mk_fvar(5, dk);
                let hd = mk_fst(ar, nat, p_bo, zh);
                let hr = mk_snd(ar, nat, p_bo, zh);
                let hn = mk_fst(ar, bs, opt_ino, hr);
                let hv = mk_snd(ar, bs, opt_ino, hr);
                let hk = mk_pair(ar, nat, bs, hd, hn);
                let dm1 = { let __hb_567 = { let __hb_322 = ar.mk_eq_typed(dk, zk, hk); let __hb_323 = ar.mk_app(zdm, zk); mk_c_cond(ar, opt_ino, __hb_322, hv, __hb_323) }; mk_lam(ar, 5, dk, __hb_567) };
                let rhs = mk_apply_dir_list(ar, dm1, zt);
                ar.mk_eq_typed(dmap, lhs, rhs)
            };
            let s1 = cp.use_lemma(tr.apply_dir_list_cons, adc_s, vec![], vec![(0, dmap, ddir_d4), (2, dd, e_tar), (3, ddl, c_tmp)])?;
            let (_, _, s1_rhs) = cp.arena().dest_eq(s1.concl)?;
            let (adl_dm1, _) = crate::logic::dest_app(cp.arena(), s1_rhs)?;
            let (_, dm1) = crate::logic::dest_app(cp.arena(), adl_dm1)?;
            let s2 = cp.use_lemma(tr.apply_dir_list_cons, adc_s, vec![], vec![(0, dmap, dm1), (2, dd, e_tmp), (3, ddl, nil_dd)])?;
            let (_, _, s2_rhs) = cp.arena().dest_eq(s2.concl)?;
            let (adl_dm2, _) = crate::logic::dest_app(cp.arena(), s2_rhs)?;
            let (_, dm2) = crate::logic::dest_app(cp.arena(), adl_dm2)?;
            let adn_s = {
                let ar = cp.arena_mut();
                let zdm = ar.mk_fvar(0, dmap);
                let lhs = mk_apply_dir_list(ar, zdm, nil_dd);
                ar.mk_eq_typed(dmap, lhs, zdm)
            };
            let s3 = cp.use_lemma(tr.apply_dir_list_nil, adn_s, vec![], vec![(0, dmap, dm2)])?;
            let full_map = cp.trans_chain(&[a, b, c, s1, s2, s3])?;
            let rk = cp.refl(k_tar)?;
            let app1 = cp.mk_comb(full_map, rk)?;
            let b_dm2 = cp.beta(dm2, k_tar)?;
            let (_, _, b2_rhs) = cp.arena().dest_eq(b_dm2.concl)?;
            let (ca2, el2) = crate::logic::dest_app(cp.arena(), b2_rhs)?;
            let (ca2b, th2) = crate::logic::dest_app(cp.arena(), ca2)?;
            let (_, cond2) = crate::logic::dest_app(cp.arena(), ca2b)?;
            // cond2 is k_tar = ekey e_tmp, which is false!
            let not_c2 = {
                let h = cp.assume(cond2);
                let r_tmp = cp.snd_pair(l, nat, p_bo, vdir, p_tmp)?;
                let fst_bo = cp.arena_mut().mk_const(crate::logic::C_FST, vec![bs, opt_ino]);
                let n_tmp = { let __hb_565 = cp.app_eq(fst_bo, r_tmp)?; let __hb_566 = cp.fst_pair(l, bs, opt_ino, vtmp, none_ino)?; cp.trans(__hb_565, __hb_566)? };
                let pair_nb = cp.arena_mut().mk_const(C_PAIR, vec![nat, bs]);
                let ek_tmp = cp.app2_eq(pair_nb, f_etmp, n_tmp)?;
                let ktar_eq_ktmp = cp.trans(h, ek_tmp)?;
                let ktmp_eq_ktar = cp.sym(ktar_eq_ktmp)?;
                let fls = cp.not_elim(l, k_tmp_neq_tar, ktmp_eq_ktar)?;
                cp.not_intro(l, cond2, fls)?
            };
            let eval2 = cp_cond_of_false(cp, l, opt_ino, not_c2, th2, el2)?;
            let b_dm1 = cp.beta(dm1, k_tar)?;
            let (_, _, b1_rhs) = cp.arena().dest_eq(b_dm1.concl)?;
            let (ca1, el1) = crate::logic::dest_app(cp.arena(), b1_rhs)?;
            let (_, th1) = crate::logic::dest_app(cp.arena(), ca1)?;
            // cond1 is k_tar = ekey e_tar, which is true!
            let r_tar = cp.snd_pair(l, nat, p_bo, vdir, p_tar)?;
            let fst_bo = cp.arena_mut().mk_const(crate::logic::C_FST, vec![bs, opt_ino]);
            let snd_bo = cp.arena_mut().mk_const(crate::logic::C_SND, vec![bs, opt_ino]);
            let n_tar = { let __hb_563 = cp.app_eq(fst_bo, r_tar)?; let __hb_564 = cp.fst_pair(l, bs, opt_ino, vtar, some_tino)?; cp.trans(__hb_563, __hb_564)? };
            let pair_nb = cp.arena_mut().mk_const(C_PAIR, vec![nat, bs]);
            let ek_tar = cp.app2_eq(pair_nb, f_etar, n_tar)?;
            let c1_true = cp.sym(ek_tar)?;
            let eval1 = cp_cond_of_true(cp, l, opt_ino, c1_true, th1, el1)?;
            let v_tar = { let __hb_561 = cp.app_eq(snd_bo, r_tar)?; let __hb_562 = cp.snd_pair(l, bs, opt_ino, vtar, some_tino)?; cp.trans(__hb_561, __hb_562)? };
            cp.trans_chain(&[app1, b_dm2, eval2, b_dm1, eval1, v_tar])?
        };

        // Prove DURABLE_ON_ACK for D5
        let dur_d5 = {
            let h_hon_tm = mk_honest_drive(cp.arena_mut(), vsc);
            let h_hon = cp.assume(h_hon_tm);
            let cr5 = mk_crash_step(cp.arena_mut(), d5, vsc);
            let cln_new = cp_clean_inode_of_nil_dw(cp, bv, lc, d5, vtino, d5_dw)?;
            let cln_dir = cp_clean_dir_of_nil_dd(cp, bv, lc, d5, k_tar, d5_dd)?;
            let dir_eq = {
                let s1 = cp_crash_preserves_clean_dir(cp, bv, tr, d5, vsc, k_tar, cln_dir)?;
                cp.trans(s1, d5_ddir_tar)?
            };
            let sec_eq = {
                let s1 = cp_crash_preserves_clean_inode(cp, bv, tr, d5, vsc, vtino, h_hon, cln_new)?;
                let rt = cp.refl(vtino)?;
                let s2 = cp.mk_comb(d5_di, rt)?;
                let lst_eq = cp.trans(s1, s2)?;
                let r_nz = cp.refl(nz)?;
                let n1 = cp.app2_eq(nth_c, lst_eq, r_nz)?;
                cp.trans(n1, d2_new_sec)?
            };
            let lv = cp_recovery_load_val_some(cp, bv, fr, vh, vprev, cr5, vdir, vtar, vtino, vnsec, vnv, dir_eq, sec_eq, h_ver_new)?;
            let imp = cp.disch(l, h_hon_tm, lv)?;
            let all_sc = cp.forall_intro(l, 13, sc, imp)?;
            let doa_s = {
                let a = cp.arena_mut();
                let zh = a.mk_fvar(0, h_ty);
                let zp = a.mk_fvar(1, d128);
                let zd = a.mk_fvar(2, disk);
                let zdr = a.mk_fvar(3, nat);
                let zn = a.mk_fvar(4, bs);
                let zexp = a.mk_fvar(5, ver_t);
                let zsc = a.mk_fvar(6, sc);
                let lhs = mk_durable_on_ack(a, zh, zp, zd, zdr, zn, zexp);
                let hon = mk_honest_drive(a, zsc);
                let cr = mk_crash_step(a, zd, zsc);
                let ld = mk_recovery_load_val(a, zh, zp, cr, zdr, zn);
                let eq = { let __hb_560 = mk_some(a, ver_t, zexp); a.mk_eq_typed(opt_v, ld, __hb_560) };
                let rhs = { let __hb_559 = mk_c_imp(a, hon, eq); mk_c_forall(a, 6, sc, __hb_559) };
                a.mk_eq_typed(b, lhs, rhs)
            };
            let u = cp.use_lemma(
                pd.durable_on_ack_unfold,
                doa_s,
                vec![],
                vec![(0, h_ty, vh), (1, d128, vprev), (2, disk, d5), (3, nat, vdir), (4, bs, vtar), (5, ver_t, vnv)],
            )?;
            cp.eq_mp_rev(u, all_sc)?
        };

        let c45 = cp.conj(l, inv_d4, dur_d5)?;
        let c345 = cp.conj(l, inv_d3, c45)?;
        let c2345 = cp.conj(l, inv_d2, c345)?;
        let full = cp.conj(l, inv_d1, c2345)?;
        cp.disch_many(l, &[h1_tm, h2_tm, h3_tm, h4_tm, h5_tm, h6_tm, h7_tm, h8_tm, h9_tm], full)
    })
}

/// Helper: prove `⊢ 1 < POW2 k` for `k >= 1` (`k_val >= 1`).
fn cp_prove_one_lt_pow2(
    cp: &mut CombProof<'_>,
    bv: &BvTheoryHashes,
    k_val: u128,
) -> Result<Step, CombError> {
    let na = &bv.pc.na;
    let nl = &na.nl;
    let l = &nl.logic;
    let nat = ty_nat(cp.arena_mut());
    let nz = mk_nat_zero(cp.arena_mut());
    let n1 = mk_nat_suc(cp.arena_mut(), nz);
    let n2 = mk_nat_suc(cp.arena_mut(), n1);
    let nk = mk_nat_numeral(cp.arena_mut(), k_val);
    let nkm1 = mk_nat_numeral(cp.arena_mut(), k_val - 1);
    let _skm1 = mk_nat_suc(cp.arena_mut(), nkm1);

    // nk = Suc nkm1
    let eq_k = {
        let a = cp_prove_nat_add_numeral(cp, na, k_val - 1, 1)?;
        let add1 = cp.nat_add_suc_r(na, nkm1, nz);
        let add0 = cp.nat_add_zero_r(na, nkm1);
        let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
        let b = { let __hb_558 = cp.app_eq(suc_c, add0)?; cp.trans(add1, __hb_558)? }; // nkm1 + Suc 0 = Suc nkm1
        // numeral(1) = Suc 0
        let one_u = cp.prove_numeral_eq_unary(na, 1)?;
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let r_km1 = cp.refl(nkm1)?;
        let c = cp.app2_eq(add_c, r_km1, one_u)?;
        let a_s = cp.sym(a)?;
        cp.trans_chain(&[a_s, c, b])? // nk = Suc nkm1
    };
    let pow2_c = cp.arena_mut().mk_const0(crate::bv::C_NAT_POW2);
    let p_k_eq = cp.app_eq(pow2_c, eq_k)?;
    let p_suc_s = {
        let a = cp.arena_mut();
        let zn = a.mk_fvar(0, nat);
        let sz = mk_nat_suc(a, zn);
        let lhs = crate::bv::mk_nat_pow2(a, sz);
        let pn = crate::bv::mk_nat_pow2(a, zn);
        let rhs = crate::godel_switch::mk_nat_bit0(a, pn);
        a.mk_eq_typed(nat, lhs, rhs)
    };
    let p_suc = cp.use_lemma(bv.pow2_suc, p_suc_s, vec![], vec![(0, nat, nkm1)])?;
    let p_km1_tm = crate::bv::mk_nat_pow2(cp.arena_mut(), nkm1);
    let b0_unf = cp.nat_bit0_unfold(na, p_km1_tm);
    let pk_eq_dbl = cp.trans_chain(&[p_k_eq, p_suc, b0_unf])?; // POW2 k = POW2 (k-1) + POW2 (k-1)

    // 0 < POW2 (k-1) => 1 <= POW2 (k-1) => ∃ d. 1 + d = POW2 (k-1)
    let p_km1 = crate::bv::mk_nat_pow2(cp.arena_mut(), nkm1);
    let pos_s = {
        let a = cp.arena_mut();
        let zn = a.mk_fvar(0, nat);
        let pn = crate::bv::mk_nat_pow2(a, zn);
        mk_nat_lt(a, nz, pn)
    };
    let pos = cp.use_lemma(bv.pow2_pos, pos_s, vec![], vec![(0, nat, nkm1)])?;
    let le1 = { let __hb_556 = cp.nat_lt_unfold(na, nz, p_km1); cp.eq_mp(__hb_556, pos)? };
    let ex_d = { let __hb_555 = cp.nat_le_unfold(na, n1, p_km1); cp.eq_mp(__hb_555, le1)? };

    // From 1 + vd = p_km1, derive 2 <= POW2 k
    let vd = cp.arena_mut().mk_fvar(71, nat);
    let hyp_d = {
        let a = cp.arena_mut();
        let s = mk_nat_add(a, n1, vd);
        a.mk_eq_typed(nat, s, p_km1)
    };
    let le2 = {
        let hd = cp.assume(hyp_d);
        let hd_s = cp.sym(hd)?;
        let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
        let dbl_eq = cp.app2_eq(add_c, hd_s, hd_s)?; // p_km1 + p_km1 = (1 + vd) + (1 + vd)
        // (1 + vd) + (1 + vd) = Suc (0 + vd) + Suc (0 + vd) = Suc (vd + Suc vd) = Suc (Suc (vd + vd)) = 2 + (vd + vd)
        let z_vd = cp.nat_add_zero_l(na, vd);
        let one_vd = {
            let a = cp.nat_add_suc_l(na, nz, vd);
            let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
            { let __hb_554 = cp.app_eq(suc_c, z_vd)?; cp.trans(a, __hb_554)? }
        }; // 1 + vd = Suc vd
        let s_vd = mk_nat_suc(cp.arena_mut(), vd);
        let s1 = cp.app2_eq(add_c, one_vd, one_vd)?; // (1+vd)+(1+vd) = Suc vd + Suc vd
        let s2 = cp.nat_add_suc_l(na, vd, s_vd); // Suc vd + Suc vd = Suc (vd + Suc vd)
        let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
        let s3 = { let __hb_553 = cp.nat_add_suc_r(na, vd, vd); cp.app_eq(suc_c, __hb_553)? }; // Suc (vd + Suc vd) = Suc (Suc (vd + vd))
        let dd = mk_nat_add(cp.arena_mut(), vd, vd);
        let two_dd = {
            let a = cp.nat_add_suc_l(na, n1, dd);
            let b = { let __hb_552 = cp.nat_add_suc_l(na, nz, dd); cp.app_eq(suc_c, __hb_552)? };
            let c = { let __hb_551 = { let __hb_321 = cp.nat_add_zero_l(na, dd); cp.app_eq(suc_c, __hb_321)? }; cp.app_eq(suc_c, __hb_551)? };
            cp.trans_chain(&[a, b, c])?
        }; // 2 + (vd + vd) = Suc (Suc (vd + vd))
        let chain = { let __hb_550 = &[pk_eq_dbl, dbl_eq, s1, s2, s3, cp.sym(two_dd)?]; cp.trans_chain(__hb_550)? };
        let pk = crate::bv::mk_nat_pow2(cp.arena_mut(), nk);
        let le_goal = { let __hb_549 = cp.sym(chain)?; cp.nat_le_from_add(na, n2, pk, dd, __hb_549)? };
        cp.exists_elim(l, ex_d, 71, nat, le_goal)?
    };
    let pk = crate::bv::mk_nat_pow2(cp.arena_mut(), nk);
    { let __hb_548 = cp.nat_lt_unfold(na, n1, pk); cp.eq_mp_rev(__hb_548, le2) }
}

/// Helper: prove `⊢ ¬(BV8_ZERO = BV8_ONE)` and `⊢ ¬(BV64_ZERO = BV64_ONE)`.
#[allow(clippy::too_many_arguments)]
fn cp_prove_bv_zero_neq_one(
    cp: &mut CombProof<'_>,
    bv: &BvTheoryHashes,
    w: &crate::bv::BvWidthHashes,
    ty_id: u32,
    zero_cid: u32,
    one_cid: u32,
    of_nat_cid: u32,
    rep_cid: u32,
    mod_cid: u32,
    bits: u128,
) -> Result<Step, CombError> {
    let na = &bv.pc.na;
    let nl = &na.nl;
    let l = &nl.logic;
    let nat = ty_nat(cp.arena_mut());
    let bty = cp.arena_mut().ty_app(ty_id, Vec::new());
    let z_tm = cp.arena_mut().mk_const0(zero_cid);
    let o_tm = cp.arena_mut().mk_const0(one_cid);
    let m_tm = cp.arena_mut().mk_const0(mod_cid);
    let nz = mk_nat_zero(cp.arena_mut());
    let n1 = mk_nat_suc(cp.arena_mut(), nz);

    let hyp = cp.arena_mut().mk_eq_typed(bty, z_tm, o_tm);
    let h = cp.assume(hyp);
    let rep_c = cp.arena_mut().mk_const0(rep_cid);
    let s1 = cp.app_eq(rep_c, h)?; // REP ZERO = REP ONE

    // REP ZERO = 0
    let rz_s = {
        let a = cp.arena_mut();
        let lhs = a.mk_app(rep_c, z_tm);
        a.mk_eq_typed(nat, lhs, nz)
    };
    let rz = cp.ref_thm(w.rep_zero, rz_s);

    // REP ONE = REP (OF_NAT (SUC 0)) = NAT_MOD (SUC 0) MOD = SUC 0
    let odef_s = {
        let a = cp.arena_mut();
        let onc = a.mk_const0(of_nat_cid);
        let rhs = a.mk_app(onc, n1);
        a.mk_eq_typed(bty, o_tm, rhs)
    };
    let odef = cp.ref_thm(w.one_def, odef_s);
    let r1 = cp.app_eq(rep_c, odef)?;
    let ron_s = {
        let a = cp.arena_mut();
        let zn = a.mk_fvar(0, nat);
        let onc = a.mk_const0(of_nat_cid);
        let lhs = { let __hb_547 = a.mk_app(onc, zn); a.mk_app(rep_c, __hb_547) };
        let rhs = crate::godel_switch::mk_nat_mod(a, zn, m_tm);
        a.mk_eq_typed(nat, lhs, rhs)
    };
    let r2 = cp.use_lemma(w.rep_of_nat, ron_s, vec![], vec![(0, nat, n1)])?;

    // 1 < MOD (since MOD = POW2 bits and 1 < POW2 bits)
    let mdef_s = {
        let a = cp.arena_mut();
        let rhs = { let __hb_546 = mk_nat_numeral(a, bits); crate::bv::mk_nat_pow2(a, __hb_546) };
        a.mk_eq_typed(nat, m_tm, rhs)
    };
    let mdef = cp.ref_thm(w.mod_def, mdef_s);
    let lt_pow = cp_prove_one_lt_pow2(cp, bv, bits)?;
    let lt_c = cp.arena_mut().mk_const0(crate::godel_switch::C_NAT_LT);
    let lt_1 = cp.arena_mut().mk_app(lt_c, n1);
    let lt_mod = { let __hb_545 = cp.app_eq(lt_1, mdef)?; cp.eq_mp_rev(__hb_545, lt_pow)? };
    let r3 = cp.nat_mod_of_lt(na, n1, m_tm, lt_mod)?;
    let ro = cp.trans_chain(&[r1, r2, r3])?; // REP ONE = SUC 0

    let z_eq_one = { let __hb_544 = &[cp.sym(rz)?, s1, ro]; cp.trans_chain(__hb_544)? }; // 0 = SUC 0
    let one_eq_z = cp.sym(z_eq_one)?;
    let neq = cp.nat_suc_neq_zero(nl, nz);
    let fls = cp.not_elim(l, neq, one_eq_z)?;
    cp.not_intro(l, hyp, fls)
}

/// Helper: prove `⊢ VERIFY_DISK_BLK h prev (SECTOR4K_TO_BYTES (BYTES_TO_SECTOR4K (ENCODE_DISK_BLK h ep sq prev []))) = SOME (ep, sq, [])`.
#[allow(clippy::too_many_arguments)]
fn cp_verify_encoded_empty_sector4k(
    cp: &mut CombProof<'_>,
    bv: &BvTheoryHashes,
    lc: &ListCombHashes,
    ct: &CoreTypesHashes,
    fr: &FramingHashes,
    h: TermId,
    ep: TermId,
    sq: TermId,
    prev: TermId,
) -> Result<Step, CombError> {
    let na = &bv.pc.na;
    let l = &na.nl.logic;
    let nat = ty_nat(cp.arena_mut());
    let u8_t = ty_bv8(cp.arena_mut());
    let u32_t = ty_bv32(cp.arena_mut());
    let u64_t = ty_bv64(cp.arena_mut());
    let b4 = ty_byte4(cp.arena_mut());
    let b8 = ty_byte8(cp.arena_mut());
    let d128 = ty_digest128(cp.arena_mut());
    let bs = ty_bytes(cp.arena_mut());
    let h_ty = ty_hash_fn(cp.arena_mut());
    let ver_t = ty_verified_blk(cp.arena_mut());
    let opt_v = ty_option(cp.arena_mut(), ver_t);
    let p_sb = ty_pair(cp.arena_mut(), u64_t, bs);

    let nil_b = mk_nil(cp.arena_mut(), u8_t);
    let enc = mk_encode_disk_blk(cp.arena_mut(), h, ep, sq, prev, nil_b);
    let pre = mk_disk_blk_preimage(cp.arena_mut(), ep, sq, prev, nil_b);
    let dig = cp.arena_mut().mk_app(h, pre);
    let frm = mk_disk_blk_frame(cp.arena_mut(), ep, sq, prev, nil_b, dig);

    // Show LIST_LEN enc = 280 <= 512
    let u_enc_s = {
        let a = cp.arena_mut();
        let zh = a.mk_fvar(0, h_ty);
        let ze = a.mk_fvar(1, u64_t);
        let zs = a.mk_fvar(2, u64_t);
        let zp = a.mk_fvar(3, d128);
        let zpl = a.mk_fvar(4, bs);
        let lhs = mk_encode_disk_blk(a, zh, ze, zs, zp, zpl);
        let zpre = mk_disk_blk_preimage(a, ze, zs, zp, zpl);
        let zdig = a.mk_app(zh, zpre);
        let rhs = mk_disk_blk_frame(a, ze, zs, zp, zpl, zdig);
        a.mk_eq_typed(bs, lhs, rhs)
    };
    let u_enc = cp.use_lemma(
        fr.encode_disk_blk_unfold,
        u_enc_s,
        vec![],
        vec![(0, h_ty, h), (1, u64_t, ep), (2, u64_t, sq), (3, d128, prev), (4, bs, nil_b)],
    )?;
    let u_frm_s = {
        let a = cp.arena_mut();
        let ze = a.mk_fvar(0, u64_t);
        let zs = a.mk_fvar(1, u64_t);
        let zp = a.mk_fvar(2, d128);
        let zpl = a.mk_fvar(3, bs);
        let zd = a.mk_fvar(4, d128);
        let lhs = mk_disk_blk_frame(a, ze, zs, zp, zpl, zd);
        let magic = a.mk_const0(C_MAGIC_WLOG);
        let body = mk_disk_blk_body(a, ze, zs, zp, zpl);
        let r_dig = mk_rep_digest128(a, zd);
        let rhs = { let __hb_543 = mk_append(a, u8_t, body, r_dig); mk_append(a, u8_t, magic, __hb_543) };
        a.mk_eq_typed(bs, lhs, rhs)
    };
    let u_frm = cp.use_lemma(
        fr.disk_blk_frame_unfold,
        u_frm_s,
        vec![],
        vec![(0, u64_t, ep), (1, u64_t, sq), (2, d128, prev), (3, bs, nil_b), (4, d128, dig)],
    )?;
    let u_body_s = {
        let a = cp.arena_mut();
        let ze = a.mk_fvar(0, u64_t);
        let zs = a.mk_fvar(1, u64_t);
        let zp = a.mk_fvar(2, d128);
        let zpl = a.mk_fvar(3, bs);
        let lhs = mk_disk_blk_body(a, ze, zs, zp, zpl);
        let ep_bs = { let __hb_542 = mk_u64_to_le8(a, ze); mk_le8_to_bytes(a, __hb_542) };
        let sq_bs = { let __hb_541 = mk_u64_to_le8(a, zs); mk_le8_to_bytes(a, __hb_541) };
        let pv_bs = mk_rep_digest128(a, zp);
        let len_pl = mk_list_len(a, u8_t, zpl);
        let pl_bs = { let __hb_540 = { let __hb_320 = mk_bv32_of_nat(a, len_pl); mk_u32_to_le4(a, __hb_320) }; mk_le4_to_bytes(a, __hb_540) };
        let rhs = { let __hb_539 = { let __hb_319 = { let __hb_61 = mk_append(a, u8_t, pl_bs, zpl); mk_append(a, u8_t, pv_bs, __hb_61) }; mk_append(a, u8_t, sq_bs, __hb_319) }; mk_append(a, u8_t, ep_bs, __hb_539) };
        a.mk_eq_typed(bs, lhs, rhs)
    };
    let u_body = cp.use_lemma(
        fr.disk_blk_body_unfold,
        u_body_s,
        vec![],
        vec![(0, u64_t, ep), (1, u64_t, sq), (2, d128, prev), (3, bs, nil_b)],
    )?;

    let len_c = cp.arena_mut().mk_const(C_LIST_LEN, vec![u8_t]);
    let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
    let len_app_s = {
        let a = cp.arena_mut();
        let tv0 = a.ty_var(0);
        let l0 = ty_list(a, tv0);
        let zx = a.mk_fvar(0, l0);
        let zy = a.mk_fvar(1, l0);
        let lhs = { let __hb_538 = mk_append(a, tv0, zx, zy); mk_list_len(a, tv0, __hb_538) };
        let rhs = { let __hb_536 = mk_list_len(a, tv0, zx); let __hb_537 = mk_list_len(a, tv0, zy); mk_nat_add(a, __hb_536, __hb_537) };
        a.mk_eq_typed(nat, lhs, rhs)
    };
    let len_app = |cp: &mut CombProof<'_>, x: TermId, y: TermId| -> Result<Step, CombError> {
        cp.use_lemma(lc.list_len_append, len_app_s, vec![(0, u8_t)], vec![(0, bs, x), (1, bs, y)])
    };

    let magic = cp.arena_mut().mk_const0(C_MAGIC_WLOG);
    let ep_bs = {
        let a = cp.arena_mut();
        let l8 = mk_u64_to_le8(a, ep);
        mk_le8_to_bytes(a, l8)
    };
    let sq_bs = {
        let a = cp.arena_mut();
        let l8 = mk_u64_to_le8(a, sq);
        mk_le8_to_bytes(a, l8)
    };
    let pv_bs = mk_rep_digest128(cp.arena_mut(), prev);
    let pl_bs = {
        let a = cp.arena_mut();
        let lp = mk_list_len(a, u8_t, nil_b);
        let b32 = mk_bv32_of_nat(a, lp);
        let l4 = mk_u32_to_le4(a, b32);
        mk_le4_to_bytes(a, l4)
    };
    let dig_bs = mk_rep_digest128(cp.arena_mut(), dig);
    let n4 = mk_nat_numeral(cp.arena_mut(), 4);
    let n8 = mk_nat_numeral(cp.arena_mut(), 8);
    let n128 = mk_nat_numeral(cp.arena_mut(), 128);
    let n512 = mk_nat_numeral(cp.arena_mut(), 512);

    let l_magic = {
        let s = { let __hb_535 = mk_list_len(cp.arena_mut(), u8_t, magic); cp.arena_mut().mk_eq_typed(nat, __hb_535, n4) };
        cp.ref_thm(fr.magic_wlog_len, s)
    };
    let l8_s = {
        let a = cp.arena_mut();
        let zt = a.mk_fvar(0, b8);
        { let __hb_534 = { let __hb_318 = mk_le8_to_bytes(a, zt); mk_list_len(a, u8_t, __hb_318) }; a.mk_eq_typed(nat, __hb_534, n8) }
    };
    let l_ep = {
        let u8l = mk_u64_to_le8(cp.arena_mut(), ep);
        cp.use_lemma(fr.le8_bytes_len, l8_s, vec![], vec![(0, b8, u8l)])?
    };
    let l_sq = {
        let u8l = mk_u64_to_le8(cp.arena_mut(), sq);
        cp.use_lemma(fr.le8_bytes_len, l8_s, vec![], vec![(0, b8, u8l)])?
    };
    let ld128_s = {
        let a = cp.arena_mut();
        let zd = a.mk_fvar(0, d128);
        { let __hb_533 = { let __hb_317 = mk_rep_digest128(a, zd); mk_list_len(a, u8_t, __hb_317) }; a.mk_eq_typed(nat, __hb_533, n128) }
    };
    let l_pv = cp.use_lemma(ct.digest128_len, ld128_s, vec![], vec![(0, d128, prev)])?;
    let l_dg = cp.use_lemma(ct.digest128_len, ld128_s, vec![], vec![(0, d128, dig)])?;
    let l4_s = {
        let a = cp.arena_mut();
        let zt = a.mk_fvar(0, b4);
        { let __hb_532 = { let __hb_316 = mk_le4_to_bytes(a, zt); mk_list_len(a, u8_t, __hb_316) }; a.mk_eq_typed(nat, __hb_532, n4) }
    };
    let l_pl_hdr = {
        let lp = mk_list_len(cp.arena_mut(), u8_t, nil_b);
        let b32 = mk_bv32_of_nat(cp.arena_mut(), lp);
        let l4 = mk_u32_to_le4(cp.arena_mut(), b32);
        cp.use_lemma(fr.le4_bytes_len, l4_s, vec![], vec![(0, b4, l4)])?
    };
    let l_nil = cp_list_len_nil(cp, na, u8_t)?;

    // Fold lengths from right to left: pl_bs ++ [] = 4, pv ++ ... = 132, sq ++ ... = 140, ep ++ ... = 148, body ++ dig = 276, magic ++ ... = 280
    let a4 = mk_append(cp.arena_mut(), u8_t, pl_bs, nil_b);
    let len_a4 = { let __hb_531 = &[
        len_app(cp, pl_bs, nil_b)?,
        cp.app2_eq(add_c, l_pl_hdr, l_nil)?,
        cp.nat_add_zero_r(na, n4),
    ]; cp.trans_chain(__hb_531)? };
    let a3 = mk_append(cp.arena_mut(), u8_t, pv_bs, a4);
    let len_a3 = { let __hb_530 = &[
        len_app(cp, pv_bs, a4)?,
        cp.app2_eq(add_c, l_pv, len_a4)?,
        cp_prove_nat_add_numeral(cp, na, 128, 4)?,
    ]; cp.trans_chain(__hb_530)? };
    let a2 = mk_append(cp.arena_mut(), u8_t, sq_bs, a3);
    let len_a2 = { let __hb_529 = &[
        len_app(cp, sq_bs, a3)?,
        cp.app2_eq(add_c, l_sq, len_a3)?,
        cp_prove_nat_add_numeral(cp, na, 8, 132)?,
    ]; cp.trans_chain(__hb_529)? };
    let _a1 = mk_append(cp.arena_mut(), u8_t, ep_bs, a2);
    let len_a1 = { let __hb_528 = &[
        len_app(cp, ep_bs, a2)?,
        cp.app2_eq(add_c, l_ep, len_a2)?,
        cp_prove_nat_add_numeral(cp, na, 8, 140)?,
    ]; cp.trans_chain(__hb_528)? };
    let body_tm = mk_disk_blk_body(cp.arena_mut(), ep, sq, prev, nil_b);
    let len_body = { let __hb_527 = cp.app_eq(len_c, u_body)?; cp.trans(__hb_527, len_a1)? }; // LIST_LEN body = 148
    let b_dig = mk_append(cp.arena_mut(), u8_t, body_tm, dig_bs);
    let len_bdig = { let __hb_526 = &[
        len_app(cp, body_tm, dig_bs)?,
        cp.app2_eq(add_c, len_body, l_dg)?,
        cp_prove_nat_add_numeral(cp, na, 148, 128)?,
    ]; cp.trans_chain(__hb_526)? };
    let _m_bdig = mk_append(cp.arena_mut(), u8_t, magic, b_dig);
    let len_mbdig = { let __hb_525 = &[
        len_app(cp, magic, b_dig)?,
        cp.app2_eq(add_c, l_magic, len_bdig)?,
        cp_prove_nat_add_numeral(cp, na, 4, 276)?,
    ]; cp.trans_chain(__hb_525)? };
    let len_enc_eq = { let __hb_524 = &[cp.app_eq(len_c, u_enc)?, cp.app_eq(len_c, u_frm)?, len_mbdig]; cp.trans_chain(__hb_524)? }; // LIST_LEN enc = 280

    // 280 <= 512
    let n280 = mk_nat_numeral(cp.arena_mut(), 280);
    let n232 = mk_nat_numeral(cp.arena_mut(), 232);
    let sum_512 = cp_prove_nat_add_numeral(cp, na, 280, 232)?;
    let le_280_512 = cp.nat_le_from_add(na, n280, n512, n232, sum_512)?;
    let le_c = cp.arena_mut().mk_const0(crate::godel_switch::C_NAT_LE);
    let r_512 = cp.refl(n512)?;
    let le_enc_512 = { let __hb_523 = cp.app2_eq(le_c, len_enc_eq, r_512)?; cp.eq_mp_rev(__hb_523, le_280_512)? };

    // Apply sector4k_roundtrip_prefix: ∃ pad. SECTOR4K_TO_BYTES (BYTES_TO_SECTOR4K enc) = APPEND enc pad
    let r4k_s = {
        let a = cp.arena_mut();
        let zbs = a.mk_fvar(0, bs);
        let zp = a.mk_fvar(1, bs);
        let hyp = { let __hb_522 = mk_list_len(a, u8_t, zbs); mk_nat_le(a, __hb_522, n512) };
        let lhs = { let __hb_521 = mk_bytes_to_sector4k(a, zbs); mk_sector4k_to_bytes(a, __hb_521) };
        let rhs = mk_append(a, u8_t, zbs, zp);
        let ex = { let __hb_520 = a.mk_eq_typed(bs, lhs, rhs); mk_c_exists(a, 1, bs, __hb_520) };
        mk_c_imp(a, hyp, ex)
    };
    let ex_pad = { let __hb_519 = cp.use_lemma(ct.sector4k_roundtrip_prefix, r4k_s, vec![], vec![(0, bs, enc)])?; cp.mp(l, __hb_519, le_enc_512)? };

    // Prove LIST_LEN [] < BV32_MOD (since LIST_LEN [] = 0 and 0 < BV32_MOD)
    let bv32_mod = cp.arena_mut().mk_const0(C_BV32_MOD);
    let nz = mk_nat_zero(cp.arena_mut());
    let mod_pos_s = mk_nat_lt(cp.arena_mut(), nz, bv32_mod);
    let mod_pos = cp.ref_thm(bv.bv32.mod_pos, mod_pos_s);
    let lt_c = cp.arena_mut().mk_const0(crate::godel_switch::C_NAT_LT);
    let r_mod = cp.refl(bv32_mod)?;
    let lt_nil_mod = { let __hb_518 = cp.app2_eq(lt_c, l_nil, r_mod)?; cp.eq_mp_rev(__hb_518, mod_pos)? };

    // Eliminate ∃ pad using verify_disk_blk_encode
    let vpad = cp.arena_mut().mk_fvar(72, bs);
    let sec_enc = mk_bytes_to_sector4k(cp.arena_mut(), enc);
    let raw_sec = mk_sector4k_to_bytes(cp.arena_mut(), sec_enc);
    let hyp_pad = {
        let a = cp.arena_mut();
        let rhs = mk_append(a, u8_t, enc, vpad);
        a.mk_eq_typed(bs, raw_sec, rhs)
    };
    let hp = cp.assume(hyp_pad);
    let ver_hp = {
        let a = cp.arena_mut();
        let vc = a.mk_const0(C_VERIFY_DISK_BLK);
        mk_app2(a, vc, h, prev)
    };
    let s1 = cp.app_eq(ver_hp, hp)?;
    let vbe_s = {
        let a = cp.arena_mut();
        let zh = a.mk_fvar(0, h_ty);
        let ze = a.mk_fvar(1, u64_t);
        let zs = a.mk_fvar(2, u64_t);
        let zp = a.mk_fvar(3, d128);
        let zpl = a.mk_fvar(4, bs);
        let zpad = a.mk_fvar(5, bs);
        let hyp = { let __hb_517 = mk_list_len(a, u8_t, zpl); mk_nat_lt(a, __hb_517, bv32_mod) };
        let zenc = mk_encode_disk_blk(a, zh, ze, zs, zp, zpl);
        let lhs = { let __hb_516 = mk_append(a, u8_t, zenc, zpad); mk_verify_disk_blk(a, zh, zp, __hb_516) };
        let zv = { let __hb_515 = mk_pair(a, u64_t, bs, zs, zpl); mk_pair(a, u64_t, p_sb, ze, __hb_515) };
        let rhs = mk_some(a, ver_t, zv);
        { let __hb_514 = a.mk_eq_typed(opt_v, lhs, rhs); mk_c_imp(a, hyp, __hb_514) }
    };
    let vbe = cp.use_lemma(
        fr.verify_disk_blk_encode,
        vbe_s,
        vec![],
        vec![(0, h_ty, h), (1, u64_t, ep), (2, u64_t, sq), (3, d128, prev), (4, bs, nil_b), (5, bs, vpad)],
    )?;
    let s2 = cp.mp(l, vbe, lt_nil_mod)?;
    let eq = cp.trans(s1, s2)?;
    let _ = (u32_t, frm);
    cp.exists_elim(l, ex_pad, 72, bs, eq)
}

/// Helper: build the standard empty-writes, empty-dirs honest `CrashSchedule`
/// `MK_CRASH_SCHED [] (λi s k. FALSE) (λi s. 0) (λi s. 0) [] (λi s. NONE)`
/// and prove `⊢ HONEST_DRIVE sched_empty`.
fn cp_mk_empty_honest_sched(
    cp: &mut CombProof<'_>,
    bv: &BvTheoryHashes,
    ct: &CoreTypesHashes,
) -> Result<(TermId, Step), CombError> {
    let l = &bv.pc.na.nl.logic;
    let b = cp.arena().ty_bool();
    let nat = ty_nat(cp.arena_mut());
    let s4k = ty_sector4k(cp.arena_mut());
    let os4k = ty_option(cp.arena_mut(), s4k);
    let dw = ty_dirty_write(cp.arena_mut());
    let dd = ty_dirty_dir(cp.arena_mut());
    let sc = ty_crash_sched(cp.arena_mut());
    let dwl = ty_list(cp.arena_mut(), dw);
    let ddl = ty_list(cp.arena_mut(), dd);
    let mask_ty = ty_fun_many(cp.arena_mut(), &[nat, nat, nat], b);
    let idx_ty = ty_fun_many(cp.arena_mut(), &[nat, nat], nat);
    let lying_ty = ty_fun_many(cp.arena_mut(), &[nat, nat], os4k);

    let (sched_tm, vals) = {
        let a = cp.arena_mut();
        let nil_dw = mk_nil(a, dw);
        let nil_dd = mk_nil(a, dd);
        let mask_f = { let __hb_513 = mk_c_false(a); mk_lam_many(a, &[(50, nat), (51, nat), (52, nat)], __hb_513) };
        let idx_0 = { let __hb_512 = mk_nat_zero(a); mk_lam_many(a, &[(50, nat), (51, nat)], __hb_512) };
        let lying_none = { let __hb_511 = mk_none(a, s4k); mk_lam_many(a, &[(50, nat), (51, nat)], __hb_511) };
        let s = mk_crash_sched(a, nil_dw, mask_f, idx_0, idx_0, nil_dd, lying_none);
        (s, [nil_dw, mask_f, idx_0, idx_0, nil_dd, lying_none])
    };
    let ftys = [dwl, mask_ty, idx_ty, idx_ty, ddl, lying_ty];
    let p_ly = cp_rec_proj_mk(cp, &ct.crash_sched_rec, 5, C_MK_CRASH_SCHED, C_SCHED_LYING_CORRUPT, &ftys, &vals)?;
    let vi = cp.arena_mut().mk_fvar(61, nat);
    let vk = cp.arena_mut().mk_fvar(62, nat);
    let s1 = { let __hb_314 = { let __hb_510 = cp.refl(vi)?; cp.mk_comb(p_ly, __hb_510)? }; let __hb_315 = cp.refl(vk)?; cp.mk_comb(__hb_314, __hb_315)? };
    let s2 = cp.beta_reduce_n(vals[5], &[vi, vk])?;
    let eq_none = cp.trans(s1, s2)?;
    let all_ik = cp.forall_intro_many(l, &[(61, nat), (62, nat)], eq_none)?;
    let hd_s = {
        let a = cp.arena_mut();
        let zs = a.mk_fvar(0, sc);
        let zi = a.mk_fvar(1, nat);
        let zk = a.mk_fvar(2, nat);
        let lc = { let __hb_509 = mk_sched_lying_corrupt(a, zs); mk_app2(a, __hb_509, zi, zk) };
        let eq = { let __hb_508 = mk_none(a, s4k); a.mk_eq_typed(os4k, lc, __hb_508) };
        let rhs = { let __hb_507 = mk_c_forall(a, 2, nat, eq); mk_c_forall(a, 1, nat, __hb_507) };
        { let __hb_506 = mk_honest_drive(a, zs); a.mk_eq_typed(b, __hb_506, rhs) }
    };
    let u = cp.use_lemma(ct.honest_drive_unfold, hd_s, vec![], vec![(0, sc, sched_tm)])?;
    let hon = cp.eq_mp_rev(u, all_ik)?;
    Ok((sched_tm, hon))
}

/// Negative Control 1 (0 hypotheses): `omit_parent_dir_fsync_violates_durable_on_ack`
/// Refutes the universal claim that omitting `fsync(dir)` (`BUGGY_OMIT_DIR_FSYNC`) still
/// satisfies `DURABLE_ON_ACK`: on a concrete honest witness where `sched_dirs = []`, the
/// unsynced rename is dropped on crash and recovery loads `old_v != new_v`.
fn admit_omit_parent_dir_fsync_violates_durable_on_ack(
    core: &mut Core,
    bv: &BvTheoryHashes,
    lc: &ListCombHashes,
    ct: &CoreTypesHashes,
    tr: &TransitionsHashes,
    fr: &FramingHashes,
    pd: &ProtocolDefHashes,
) -> Result<Hash, CombError> {
    let pc = &bv.pc;
    let na = &pc.na;
    let nl = &na.nl;
    let l = &nl.logic;
    admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let u8_t = ty_bv8(cp.arena_mut());
        let u32_t = ty_bv32(cp.arena_mut());
        let u64_t = ty_bv64(cp.arena_mut());
        let d128 = ty_digest128(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let s4k = ty_sector4k(cp.arena_mut());
        let ls4k = ty_list(cp.arena_mut(), s4k);
        let opt_ino = ty_option(cp.arena_mut(), nat);
        let opt_s4k = ty_option(cp.arena_mut(), s4k);
        let fdt = ty_fd_target(cp.arena_mut());
        let dk = ty_dir_key(cp.arena_mut());
        let dw = ty_dirty_write(cp.arena_mut());
        let dwl = ty_list(cp.arena_mut(), dw);
        let dd = ty_dirty_dir(cp.arena_mut());
        let ddl = ty_list(cp.arena_mut(), dd);
        let fe = ty_fail_event(cp.arena_mut());
        let disk = ty_posix_disk(cp.arena_mut());
        let sc = ty_crash_sched(cp.arena_mut());
        let h_ty = ty_hash_fn(cp.arena_mut());
        let ver_t = ty_verified_blk(cp.arena_mut());
        let opt_v = ty_option(cp.arena_mut(), ver_t);
        let p_sb = ty_pair(cp.arena_mut(), u64_t, bs);
        let p_ns = ty_pair(cp.arena_mut(), nat, s4k);

        let nz = mk_nat_zero(cp.arena_mut());
        let n1 = mk_nat_suc(cp.arena_mut(), nz);
        let nil_b = mk_nil(cp.arena_mut(), u8_t);
        let nil_dw = mk_nil(cp.arena_mut(), dw);
        let nil_dd = mk_nil(cp.arena_mut(), dd);
        let nil_s4k = mk_nil(cp.arena_mut(), s4k);
        let nil_fe = mk_nil(cp.arena_mut(), fe);

        // Universal claim to refute:
        // ∀ h prev d dir tmp_name target_name tmp_ino old_ino tmp_fd old_sec new_sec old_v new_v.
        //   (preconditions) ==> DURABLE_ON_ACK h prev (BUGGY_OMIT_DIR_FSYNC ...) dir target_name new_v
        let vh = cp.arena_mut().mk_fvar(0, h_ty);
        let vprev = cp.arena_mut().mk_fvar(1, d128);
        let vd = cp.arena_mut().mk_fvar(2, disk);
        let vdir = cp.arena_mut().mk_fvar(3, nat);
        let vtmp = cp.arena_mut().mk_fvar(4, bs);
        let vtar = cp.arena_mut().mk_fvar(5, bs);
        let vtino = cp.arena_mut().mk_fvar(6, nat);
        let voino = cp.arena_mut().mk_fvar(7, nat);
        let vfd = cp.arena_mut().mk_fvar(8, u32_t);
        let vosec = cp.arena_mut().mk_fvar(9, s4k);
        let vnsec = cp.arena_mut().mk_fvar(10, s4k);
        let vov = cp.arena_mut().mk_fvar(11, ver_t);
        let vnv = cp.arena_mut().mk_fvar(12, ver_t);

        let claim_body = {
            let a = cp.arena_mut();
            let k_tmp = mk_pair(a, nat, bs, vdir, vtmp);
            let k_tar = mk_pair(a, nat, bs, vdir, vtar);
            let c1 = { let __hb_505 = a.mk_eq_typed(bs, vtmp, vtar); mk_c_not(a, __hb_505) };
            let c2 = { let __hb_504 = a.mk_eq_typed(nat, vtino, voino); mk_c_not(a, __hb_504) };
            let c3 = { let __hb_503 = mk_disk_dirty_writes(a, vd); a.mk_eq_typed(dwl, __hb_503, nil_dw) };
            let c4 = { let __hb_502 = mk_disk_dirty_dirs(a, vd); a.mk_eq_typed(ddl, __hb_502, nil_dd) };
            let c5 = { let de = mk_disk_dir_entries(a, vd); let lhs = a.mk_app(de, k_tmp); let rhs = mk_some(a, nat, vtino); a.mk_eq_typed(opt_ino, lhs, rhs) };
            let c6 = { let dd0 = mk_disk_durable_dir(a, vd); let lhs = a.mk_app(dd0, k_tar); let rhs = mk_some(a, nat, voino); a.mk_eq_typed(opt_ino, lhs, rhs) };
            let c7 = { let di0 = mk_disk_durable_inodes(a, vd); let lst = a.mk_app(di0, voino); let lhs = mk_list_nth(a, s4k, lst, nz); let rhs = mk_some(a, s4k, vosec); a.mk_eq_typed(opt_s4k, lhs, rhs) };
            let c8 = { let __hb_494 = { let __hb_310 = mk_sector4k_to_bytes(a, vosec); mk_verify_disk_blk(a, vh, vprev, __hb_310) }; let __hb_495 = mk_some(a, ver_t, vov); a.mk_eq_typed(opt_v, __hb_494, __hb_495) };
            let c9 = { let __hb_492 = { let __hb_309 = mk_sector4k_to_bytes(a, vnsec); mk_verify_disk_blk(a, vh, vprev, __hb_309) }; let __hb_493 = mk_some(a, ver_t, vnv); a.mk_eq_typed(opt_v, __hb_492, __hb_493) };
            let buggy = mk_buggy_omit_dir_fsync(a, vd, vtino, vnsec, vfd, vdir, vtmp, vtar);
            let g = mk_durable_on_ack(a, vh, vprev, buggy, vdir, vtar, vnv);
            let mut acc = g;
            for p in [c9, c8, c7, c6, c5, c4, c3, c2, c1] {
                acc = mk_c_imp(a, p, acc);
            }
            acc
        };
        let vars = [
            (0, h_ty),
            (1, d128),
            (2, disk),
            (3, nat),
            (4, bs),
            (5, bs),
            (6, nat),
            (7, nat),
            (8, u32_t),
            (9, s4k),
            (10, s4k),
            (11, ver_t),
            (12, ver_t),
        ];
        let claim = {
            let a = cp.arena_mut();
            let mut cur = claim_body;
            for &(vid, ty) in vars.iter().rev() {
                cur = mk_c_forall(a, vid, ty, cur);
            }
            cur
        };

        let h_claim = cp.assume(claim);

        // Concrete witness
        let w_h = {
            let a = cp.arena_mut();
            { let __hb_491 = mk_digest128_zero(a); mk_lam(a, 50, bs, __hb_491) }
        };
        let w_prev = mk_digest128_zero(cp.arena_mut());
        let w_dir = nz;
        let w_tar = nil_b;
        let w_tmp = { let __hb_490 = mk_bv8_zero(cp.arena_mut()); mk_cons(cp.arena_mut(), u8_t, __hb_490, nil_b) };
        let w_oino = nz;
        let w_tino = n1;
        let w_fd = mk_bv32_of_nat(cp.arena_mut(), nz);
        let b0 = mk_bv64_zero(cp.arena_mut());
        let b1 = mk_bv64_one(cp.arena_mut());
        let w_ov = {
            let a = cp.arena_mut();
            { let __hb_489 = mk_pair(a, u64_t, bs, b0, nil_b); mk_pair(a, u64_t, p_sb, b0, __hb_489) }
        };
        let w_nv = {
            let a = cp.arena_mut();
            { let __hb_488 = mk_pair(a, u64_t, bs, b0, nil_b); mk_pair(a, u64_t, p_sb, b1, __hb_488) }
        };
        let w_osec = {
            let a = cp.arena_mut();
            let enc = mk_encode_disk_blk(a, w_h, b0, b0, w_prev, nil_b);
            mk_bytes_to_sector4k(a, enc)
        };
        let w_nsec = {
            let a = cp.arena_mut();
            let enc = mk_encode_disk_blk(a, w_h, b1, b0, w_prev, nil_b);
            mk_bytes_to_sector4k(a, enc)
        };

        let w_k_tmp = mk_pair(cp.arena_mut(), nat, bs, w_dir, w_tmp);
        let w_k_tar = mk_pair(cp.arena_mut(), nat, bs, w_dir, w_tar);
        let w_inodes = {
            let a = cp.arena_mut();
            let vi = a.mk_fvar(51, nat);
            let lst_old = mk_cons(a, s4k, w_osec, nil_s4k);
            { let __hb_487 = { let __hb_308 = a.mk_eq_typed(nat, vi, w_oino); mk_c_cond(a, ls4k, __hb_308, lst_old, nil_s4k) }; mk_lam(a, 51, nat, __hb_487) }
        };
        let w_dir_entries = {
            let a = cp.arena_mut();
            let vk = a.mk_fvar(52, dk);
            { let __hb_486 = { let __hb_305 = a.mk_eq_typed(dk, vk, w_k_tmp); let __hb_306 = mk_some(a, nat, w_tino); let __hb_307 = mk_some(a, nat, w_oino); mk_c_cond(a, opt_ino, __hb_305, __hb_306, __hb_307) }; mk_lam(a, 52, dk, __hb_486) }
        };
        let w_durable_dir = {
            let a = cp.arena_mut();
            { let __hb_485 = mk_some(a, nat, w_oino); mk_lam(a, 52, dk, __hb_485) }
        };
        let w_open_fds = {
            let a = cp.arena_mut();
            { let __hb_484 = mk_none(a, fdt); a.mk_abs(u32_t, __hb_484) }
        };
        let d_vals = [w_inodes, w_inodes, nil_dw, w_dir_entries, w_durable_dir, nil_dd, w_open_fds, nil_fe];
        let w_d = mk_posix_disk(cp.arena_mut(), d_vals[0], d_vals[1], d_vals[2], d_vals[3], d_vals[4], d_vals[5], d_vals[6], d_vals[7]);
        let ftys = disk_field_tys(cp.arena_mut());

        // Instantiate claim
        let mut inst = h_claim;
        for t in [w_h, w_prev, w_d, w_dir, w_tmp, w_tar, w_tino, w_oino, w_fd, w_osec, w_nsec, w_ov, w_nv] {
            inst = cp.forall_elim(l, inst, t)?;
        }

        // Discharge all 9 preconditions
        let p1 = { let __hb_483 = mk_bv8_zero(cp.arena_mut()); cp_list_cons_neq_nil(cp, nl, u8_t, __hb_483, nil_b)? };
        let p2 = cp.nat_suc_neq_zero(nl, nz);
        let p3 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 2, C_MK_POSIX_DISK, C_DISK_DIRTY_WRITES, &ftys, &d_vals)?;
        let p4 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 5, C_MK_POSIX_DISK, C_DISK_DIRTY_DIRS, &ftys, &d_vals)?;
        let p5 = {
            let pr = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 3, C_MK_POSIX_DISK, C_DISK_DIR_ENTRIES, &ftys, &d_vals)?;
            let s1 = { let __hb_482 = cp.refl(w_k_tmp)?; cp.mk_comb(pr, __hb_482)? };
            let s2 = cp.beta(w_dir_entries, w_k_tmp)?;
            let (_, _, s2_rhs) = cp.arena().dest_eq(s2.concl)?;
            let (ca, el) = crate::logic::dest_app(cp.arena(), s2_rhs)?;
            let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
            let s3 = cp_cond_refl(cp, l, opt_ino, w_k_tmp, th, el)?;
            cp.trans_chain(&[s1, s2, s3])?
        };
        let p6 = {
            let pr = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 4, C_MK_POSIX_DISK, C_DISK_DURABLE_DIR, &ftys, &d_vals)?;
            let s1 = { let __hb_481 = cp.refl(w_k_tar)?; cp.mk_comb(pr, __hb_481)? };
            let s2 = cp.beta(w_durable_dir, w_k_tar)?;
            cp.trans(s1, s2)?
        };
        let p7 = {
            let pr = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 1, C_MK_POSIX_DISK, C_DISK_DURABLE_INODES, &ftys, &d_vals)?;
            let s1 = { let __hb_480 = cp.refl(w_oino)?; cp.mk_comb(pr, __hb_480)? };
            let s2 = cp.beta(w_inodes, w_oino)?;
            let (_, _, s2_rhs) = cp.arena().dest_eq(s2.concl)?;
            let (ca, el) = crate::logic::dest_app(cp.arena(), s2_rhs)?;
            let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
            let s3 = cp_cond_refl(cp, l, ls4k, w_oino, th, el)?;
            let lst_eq = cp.trans_chain(&[s1, s2, s3])?;
            let nth_c = cp.arena_mut().mk_const(crate::godel_switch::C_LIST_NTH, vec![s4k]);
            let n1_th = { let __hb_479 = cp.refl(nz)?; cp.app2_eq(nth_c, lst_eq, __hb_479)? };
            let n2_th = cp_list_nth_cons_zero(cp, na, s4k, w_osec, nil_s4k)?;
            cp.trans(n1_th, n2_th)?
        };
        let p8 = cp_verify_encoded_empty_sector4k(cp, bv, lc, ct, fr, w_h, b0, b0, w_prev)?;
        let p9 = cp_verify_encoded_empty_sector4k(cp, bv, lc, ct, fr, w_h, b1, b0, w_prev)?;

        let mut doa = inst;
        for p in [p1, p2, p3, p4, p5, p6, p7, p8, p9] {
            doa = cp.mp(l, doa, p)?;
        }

        // Unfold DURABLE_ON_ACK and instantiate on sched_empty (drops all dirty_dirs!)
        let buggy = mk_buggy_omit_dir_fsync(cp.arena_mut(), w_d, w_tino, w_nsec, w_fd, w_dir, w_tmp, w_tar);
        let (sched_empty, hon_empty) = cp_mk_empty_honest_sched(cp, bv, ct)?;
        let doa_s = {
            let a = cp.arena_mut();
            let zh = a.mk_fvar(0, h_ty);
            let zp = a.mk_fvar(1, d128);
            let zd = a.mk_fvar(2, disk);
            let zdr = a.mk_fvar(3, nat);
            let zn = a.mk_fvar(4, bs);
            let zexp = a.mk_fvar(5, ver_t);
            let zsc = a.mk_fvar(6, sc);
            let lhs = mk_durable_on_ack(a, zh, zp, zd, zdr, zn, zexp);
            let hon = mk_honest_drive(a, zsc);
            let cr = mk_crash_step(a, zd, zsc);
            let ld = mk_recovery_load_val(a, zh, zp, cr, zdr, zn);
            let eq = { let __hb_478 = mk_some(a, ver_t, zexp); a.mk_eq_typed(opt_v, ld, __hb_478) };
            let rhs = { let __hb_477 = mk_c_imp(a, hon, eq); mk_c_forall(a, 6, sc, __hb_477) };
            a.mk_eq_typed(b, lhs, rhs)
        };
        let u_doa = cp.use_lemma(
            pd.durable_on_ack_unfold,
            doa_s,
            vec![],
            vec![(0, h_ty, w_h), (1, d128, w_prev), (2, disk, buggy), (3, nat, w_dir), (4, bs, w_tar), (5, ver_t, w_nv)],
        )?;
        let claimed_new = { let __hb_476 = { let __hb_304 = cp.eq_mp(u_doa, doa)?; cp.forall_elim(l, __hb_304, sched_empty)? }; cp.mp(l, __hb_476, hon_empty)? };

        // Now show RECOVERY_LOAD_VAL on CRASH_STEP buggy sched_empty actually returns SOME w_ov!
        let cr_bug = mk_crash_step(cp.arena_mut(), buggy, sched_empty);
        let u_bug = {
            let s = {
                let a = cp.arena_mut();
                let zd = a.mk_fvar(0, disk);
                let zi = a.mk_fvar(1, nat);
                let zs = a.mk_fvar(2, s4k);
                let zf = a.mk_fvar(3, u32_t);
                let zdr = a.mk_fvar(4, nat);
                let ztm = a.mk_fvar(5, bs);
                let zta = a.mk_fvar(6, bs);
                let lhs = mk_buggy_omit_dir_fsync(a, zd, zi, zs, zf, zdr, ztm, zta);
                let rhs = mk_atomic_write_d4(a, zd, zi, zs, zf, zdr, ztm, zta);
                a.mk_eq_typed(disk, lhs, rhs)
            };
            cp.use_lemma(
                pd.buggy_omit_dir_fsync_unfold,
                s,
                vec![],
                vec![(0, disk, w_d), (1, nat, w_tino), (2, s4k, w_nsec), (3, u32_t, w_fd), (4, nat, w_dir), (5, bs, w_tmp), (6, bs, w_tar)],
            )?
        };
        let d1 = mk_atomic_write_d1(cp.arena_mut(), w_d, w_tino, w_nsec);
        let d2 = mk_atomic_write_d2(cp.arena_mut(), w_d, w_tino, w_nsec);
        let d3 = mk_atomic_write_d3(cp.arena_mut(), w_d, w_tino, w_nsec, w_fd);
        let d4 = mk_atomic_write_d4(cp.arena_mut(), w_d, w_tino, w_nsec, w_fd, w_dir, w_tmp, w_tar);
        let ddir_c = cp.arena_mut().mk_const0(C_DISK_DURABLE_DIR);
        let di_c = cp.arena_mut().mk_const0(C_DISK_DURABLE_INODES);

        // With sched_empty, sched_writes = [] and sched_dirs = [], so crash_step preserves BOTH durable_inodes and durable_dir!
        let (cr_ddir_eq, cr_di_eq) = {
            let build_cs_vals = |a: &mut HolArena, zd: TermId, zs: TermId| -> [TermId; 8] {
                let vw = a.mk_fvar(3, dw);
                let ve = a.mk_fvar(4, dd);
                let idw = { let __hb_475 = { let __hb_303 = mk_disk_dirty_writes(a, zd); mk_list_mem(a, dw, vw, __hb_303) }; mk_lam(a, 3, dw, __hb_475) };
                let fw = { let __hb_474 = mk_sched_writes(a, zs); mk_list_filter(a, dw, idw, __hb_474) };
                let di1 = { let __hb_473 = mk_disk_durable_inodes(a, zd); mk_apply_crash_writes(a, zs, __hb_473, fw) };
                let di2 = mk_apply_lying_corrupt(a, zs, di1);
                let idd = { let __hb_472 = { let __hb_302 = mk_disk_dirty_dirs(a, zd); mk_list_mem(a, dd, ve, __hb_302) }; mk_lam(a, 4, dd, __hb_472) };
                let dds = { let __hb_471 = mk_sched_dirs(a, zs); mk_list_filter(a, dd, idd, __hb_471) };
                let dd1 = { let __hb_470 = mk_disk_durable_dir(a, zd); mk_apply_dir_list(a, __hb_470, dds) };
                let efds = { let __hb_469 = mk_none(a, fdt); a.mk_abs(u32_t, __hb_469) };
                [di2, di2, nil_dw, dd1, dd1, nil_dd, efds, mk_disk_fault_log(a, zd)]
            };
            let cs_s = {
                let a = cp.arena_mut();
                let zd = a.mk_fvar(0, disk);
                let zs = a.mk_fvar(1, sc);
                let vs = build_cs_vals(a, zd, zs);
                let rhs = mk_posix_disk(a, vs[0], vs[1], vs[2], vs[3], vs[4], vs[5], vs[6], vs[7]);
                { let __hb_468 = mk_crash_step(a, zd, zs); a.mk_eq_typed(disk, __hb_468, rhs) }
            };
            let u = cp.use_lemma(tr.crash_step_unfold, cs_s, vec![], vec![(0, disk, buggy), (1, sc, sched_empty)])?;
            let vals = build_cs_vals(cp.arena_mut(), buggy, sched_empty);
            let sc_ftys = [
                dwl,
                ty_fun_many(cp.arena_mut(), &[nat, nat, nat], b),
                ty_fun_many(cp.arena_mut(), &[nat, nat], nat),
                ty_fun_many(cp.arena_mut(), &[nat, nat], nat),
                ddl,
                ty_fun_many(cp.arena_mut(), &[nat, nat], opt_s4k),
            ];
            let sc_vals = {
                let a = cp.arena_mut();
                let mask_f = { let __hb_467 = mk_c_false(a); mk_lam_many(a, &[(50, nat), (51, nat), (52, nat)], __hb_467) };
                let idx_0 = mk_lam_many(a, &[(50, nat), (51, nat)], nz);
                let lying_none = { let __hb_466 = mk_none(a, s4k); mk_lam_many(a, &[(50, nat), (51, nat)], __hb_466) };
                [nil_dw, mask_f, idx_0, idx_0, nil_dd, lying_none]
            };
            // durable_dir (crash_step buggy sched_empty) = durable_dir buggy
            let sd_nil = cp_rec_proj_mk(cp, &ct.crash_sched_rec, 4, C_MK_CRASH_SCHED, C_SCHED_DIRS, &sc_ftys, &sc_vals)?;
            let idd = {
                let a = cp.arena_mut();
                let ve = a.mk_fvar(4, dd);
                { let __hb_465 = { let __hb_301 = mk_disk_dirty_dirs(a, buggy); mk_list_mem(a, dd, ve, __hb_301) }; mk_lam(a, 4, dd, __hb_465) }
            };
            let flt_dd_c = cp.arena_mut().mk_const(C_LIST_FILTER, vec![dd]);
            let dds_nil = { let __hb_299 = { let __hb_464 = cp.refl(idd)?; cp.app2_eq(flt_dd_c, __hb_464, sd_nil)? }; let __hb_300 = cp_filter_nil(cp, lc, dd, idd)?; cp.trans(__hb_299, __hb_300)? };
            let adl_c = cp.arena_mut().mk_const0(C_APPLY_DIR_LIST);
            let ddir_bug = mk_disk_durable_dir(cp.arena_mut(), buggy);
            let adn_s = {
                let a = cp.arena_mut();
                let zdm = { let __hb_463 = ty_dir_map(a); a.mk_fvar(0, __hb_463) };
                { let dm = ty_dir_map(a); let lhs = mk_apply_dir_list(a, zdm, nil_dd); a.mk_eq_typed(dm, lhs, zdm) }
            };
            let dd_eq = { let __hb_461 = &[
                cp.app_eq(ddir_c, u)?,
                cp_rec_proj_mk(cp, &ct.posix_disk_rec, 4, C_MK_POSIX_DISK, C_DISK_DURABLE_DIR, &ftys, &vals)?,
                { let __hb_297 = cp.refl(ddir_bug)?; cp.app2_eq(adl_c, __hb_297, dds_nil)? },
                { let __hb_296 = vec![(0, ty_dir_map(cp.arena_mut()), ddir_bug)]; cp.use_lemma(tr.apply_dir_list_nil, adn_s, vec![], __hb_296)? },
            ]; cp.trans_chain(__hb_461)? };
            // durable_inodes (crash_step buggy sched_empty) = durable_inodes buggy
            let sw_nil = cp_rec_proj_mk(cp, &ct.crash_sched_rec, 0, C_MK_CRASH_SCHED, C_SCHED_WRITES, &sc_ftys, &sc_vals)?;
            let idw = {
                let a = cp.arena_mut();
                let vw = a.mk_fvar(3, dw);
                { let __hb_460 = { let __hb_295 = mk_disk_dirty_writes(a, buggy); mk_list_mem(a, dw, vw, __hb_295) }; mk_lam(a, 3, dw, __hb_460) }
            };
            let flt_dw_c = cp.arena_mut().mk_const(C_LIST_FILTER, vec![dw]);
            let fw_nil = { let __hb_293 = { let __hb_459 = cp.refl(idw)?; cp.app2_eq(flt_dw_c, __hb_459, sw_nil)? }; let __hb_294 = cp_filter_nil(cp, lc, dw, idw)?; cp.trans(__hb_293, __hb_294)? };
            let alch_s = {
                let a = cp.arena_mut();
                let zs = a.mk_fvar(0, sc);
                let zm = { let __hb_458 = ty_inode_map(a); a.mk_fvar(1, __hb_458) };
                { let im = ty_inode_map(a); let h0 = mk_honest_drive(a, zs); let lhs = mk_apply_lying_corrupt(a, zs, zm); let eq = a.mk_eq_typed(im, lhs, zm); mk_c_imp(a, h0, eq) }
            };
            let di1_tm = {
                let a = cp.arena_mut();
                let fw = { let __hb_455 = mk_sched_writes(a, sched_empty); mk_list_filter(a, dw, idw, __hb_455) };
                { let __hb_454 = mk_disk_durable_inodes(a, buggy); mk_apply_crash_writes(a, sched_empty, __hb_454, fw) }
            };
            let rem_lc = { let __hb_453 = { let __hb_291 = vec![(0, sc, sched_empty), (1, ty_inode_map(cp.arena_mut()), di1_tm)]; cp.use_lemma(tr.apply_lying_corrupt_honest, alch_s, vec![], __hb_291)? }; cp.mp(
                l,__hb_453,
                hon_empty,
            )? };
            let acw_c = cp.arena_mut().mk_const0(C_APPLY_CRASH_WRITES);
            let di_bug = mk_disk_durable_inodes(cp.arena_mut(), buggy);
            let acn_s = {
                let a = cp.arena_mut();
                let zs = a.mk_fvar(0, sc);
                let zm = { let __hb_452 = ty_inode_map(a); a.mk_fvar(1, __hb_452) };
                { let im = ty_inode_map(a); let lhs = mk_apply_crash_writes(a, zs, zm, nil_dw); a.mk_eq_typed(im, lhs, zm) }
            };
            let di_eq = { let __hb_450 = &[
                cp.app_eq(di_c, u)?,
                cp_rec_proj_mk(cp, &ct.posix_disk_rec, 1, C_MK_POSIX_DISK, C_DISK_DURABLE_INODES, &ftys, &vals)?,
                rem_lc,
                { let __hb_289 = &[cp.refl(sched_empty)?, cp.refl(di_bug)?, fw_nil]; cp.app_many_eq(acw_c, __hb_289)? },
                { let __hb_288 = vec![(0, sc, sched_empty), (1, ty_inode_map(cp.arena_mut()), di_bug)]; cp.use_lemma(tr.apply_crash_writes_nil, acn_s, vec![], __hb_288)? },
            ]; cp.trans_chain(__hb_450)? };
            (dd_eq, di_eq)
        };

        // durable_dir buggy k_tar = durable_dir w_d k_tar = SOME w_oino
        let u_d1 = {
            let s = {
                let a = cp.arena_mut();
                let zd = a.mk_fvar(0, disk);
                let zi = a.mk_fvar(1, nat);
                let zs = a.mk_fvar(2, s4k);
                { let __hb_448 = mk_atomic_write_d1(a, zd, zi, zs); let __hb_449 = mk_disk_write_sector(a, zd, zi, nz, zs); a.mk_eq_typed(disk, __hb_448, __hb_449) }
            };
            cp.use_lemma(pd.atomic_write_d1_unfold, s, vec![], vec![(0, disk, w_d), (1, nat, w_tino), (2, s4k, w_nsec)])?
        };
        let u_d2 = {
            let s = {
                let a = cp.arena_mut();
                let zd = a.mk_fvar(0, disk);
                let zi = a.mk_fvar(1, nat);
                let zs = a.mk_fvar(2, s4k);
                { let __hb_446 = mk_atomic_write_d2(a, zd, zi, zs); let __hb_447 = { let __hb_287 = mk_atomic_write_d1(a, zd, zi, zs); mk_disk_fsync_file(a, __hb_287, zi) }; a.mk_eq_typed(disk, __hb_446, __hb_447) }
            };
            cp.use_lemma(pd.atomic_write_d2_unfold, s, vec![], vec![(0, disk, w_d), (1, nat, w_tino), (2, s4k, w_nsec)])?
        };
        let u_d3 = {
            let s = {
                let a = cp.arena_mut();
                let zd = a.mk_fvar(0, disk);
                let zi = a.mk_fvar(1, nat);
                let zs = a.mk_fvar(2, s4k);
                let zf = a.mk_fvar(3, u32_t);
                { let __hb_444 = mk_atomic_write_d3(a, zd, zi, zs, zf); let __hb_445 = { let __hb_286 = mk_atomic_write_d2(a, zd, zi, zs); mk_disk_close_fd(a, __hb_286, zf) }; a.mk_eq_typed(disk, __hb_444, __hb_445) }
            };
            cp.use_lemma(pd.atomic_write_d3_unfold, s, vec![], vec![(0, disk, w_d), (1, nat, w_tino), (2, s4k, w_nsec), (3, u32_t, w_fd)])?
        };
        let u_d4 = {
            let s = {
                let a = cp.arena_mut();
                let zd = a.mk_fvar(0, disk);
                let zi = a.mk_fvar(1, nat);
                let zs = a.mk_fvar(2, s4k);
                let zf = a.mk_fvar(3, u32_t);
                let zdr = a.mk_fvar(4, nat);
                let ztm = a.mk_fvar(5, bs);
                let zta = a.mk_fvar(6, bs);
                { let __hb_442 = mk_atomic_write_d4(a, zd, zi, zs, zf, zdr, ztm, zta); let __hb_443 = { let __hb_285 = mk_atomic_write_d3(a, zd, zi, zs, zf); mk_disk_rename(a, __hb_285, zdr, ztm, zdr, zta) }; a.mk_eq_typed(disk, __hb_442, __hb_443) }
            };
            cp.use_lemma(pd.atomic_write_d4_unfold, s, vec![], vec![(0, disk, w_d), (1, nat, w_tino), (2, s4k, w_nsec), (3, u32_t, w_fd), (4, nat, w_dir), (5, bs, w_tmp), (6, bs, w_tar)])?
        };
        let bug_ddir_eq = { let __hb_441 = &[
            cp.app_eq(ddir_c, u_bug)?,
            cp.app_eq(ddir_c, u_d4)?,
            cp_disk_rename_proj(cp, ct, tr, d3, w_dir, w_tmp, w_dir, w_tar, 4, C_DISK_DURABLE_DIR)?,
            cp.app_eq(ddir_c, u_d3)?,
            cp_disk_close_fd_proj(cp, ct, tr, d2, w_fd, 4, C_DISK_DURABLE_DIR)?,
            cp.app_eq(ddir_c, u_d2)?,
            cp_disk_fsync_file_proj(cp, ct, tr, d1, w_tino, 4, C_DISK_DURABLE_DIR)?,
            cp.app_eq(ddir_c, u_d1)?,
            cp_disk_write_proj(cp, ct, tr, w_d, w_tino, nz, w_nsec, 4, C_DISK_DURABLE_DIR)?,
        ]; cp.trans_chain(__hb_441)? };
        let cr_dir_tar = { let __hb_284 = &[{ let __hb_440 = cp.refl(w_k_tar)?; cp.mk_comb(cr_ddir_eq, __hb_440)? }, { let __hb_58 = cp.refl(w_k_tar)?; cp.mk_comb(bug_ddir_eq, __hb_58)? }, p6]; cp.trans_chain(__hb_284)? };

        // durable_inodes buggy w_oino = durable_inodes w_d w_oino (apply_write_list_preserves_other!)
        let d2_di_oino = {
            let s_d2 = { let __hb_438 = cp.app_eq(di_c, u_d2)?; let __hb_439 = cp_disk_fsync_file_proj(cp, ct, tr, d1, w_tino, 1, C_DISK_DURABLE_INODES)?; cp.trans(__hb_438, __hb_439)? };
            let is_tino = {
                let a = cp.arena_mut();
                let vw = a.mk_fvar(2, dw);
                { let __hb_437 = { let __hb_283 = mk_fst(a, nat, p_ns, vw); a.mk_eq_typed(nat, __hb_283, w_tino) }; mk_lam(a, 2, dw, __hb_437) }
            };
            let to_c = { let __hb_436 = mk_disk_dirty_writes(cp.arena_mut(), d1); mk_list_filter(cp.arena_mut(), dw, is_tino, __hb_436) };
            // Every w in to_c has FST w = w_tino != w_oino
            let hyp_other = {
                let vw = cp.arena_mut().mk_fvar(85, dw);
                let m = mk_list_mem(cp.arena_mut(), dw, vw, to_c);
                let hm = cp.assume(m);
                let fm_s = {
                    let a = cp.arena_mut();
                    let tv0 = a.ty_var(0);
                    let l0 = ty_list(a, tv0);
                    let pty = a.ty_fun(tv0, b);
                    let zp = a.mk_fvar(0, pty);
                    let zx = a.mk_fvar(1, tv0);
                    let zxs = a.mk_fvar(2, l0);
                    { let __hb_434 = { let __hb_282 = mk_list_filter(a, tv0, zp, zxs); mk_list_mem(a, tv0, zx, __hb_282) }; let __hb_435 = { let __hb_280 = a.mk_app(zp, zx); let __hb_281 = mk_list_mem(a, tv0, zx, zxs); mk_c_and(a, __hb_280, __hb_281) }; a.mk_eq_typed(b, __hb_434, __hb_435) }
                };
                let pty_dw = cp.arena_mut().ty_fun(dw, b);
                let dw_d1 = mk_disk_dirty_writes(cp.arena_mut(), d1);
                let fm = cp.use_lemma(lc.list_filter_mem, fm_s, vec![(0, dw)], vec![(0, pty_dw, is_tino), (1, dw, vw), (2, dwl, dw_d1)])?;
                let fw_eq_t = { let __hb_432 = cp.beta(is_tino, vw)?; let __hb_433 = { let __hb_279 = cp.eq_mp(fm, hm)?; cp.conj_l(l, __hb_279)? }; cp.eq_mp(__hb_432, __hb_433)? };
                let eq_o = { let __hb_431 = mk_fst(cp.arena_mut(), nat, p_ns, vw); cp.arena_mut().mk_eq_typed(nat, __hb_431, w_oino) };
                let ho = cp.assume(eq_o);
                let fls = { let __hb_430 = { let __hb_278 = cp.sym(fw_eq_t)?; cp.trans(__hb_278, ho)? }; cp.not_elim(l, p2, __hb_430)? };
                { let __hb_429 = { let __hb_277 = cp.not_intro(l, eq_o, fls)?; cp.disch(l, m, __hb_277)? }; cp.forall_intro(l, 85, dw, __hb_429)? }
            };
            let awpo_s = {
                let a = cp.arena_mut();
                let zws = a.mk_fvar(0, dwl);
                let zm = { let __hb_428 = ty_inode_map(a); a.mk_fvar(1, __hb_428) };
                let zi = a.mk_fvar(2, nat);
                let zw = a.mk_fvar(3, dw);
                let hyp = { let __hb_427 = { let __hb_275 = mk_list_mem(a, dw, zw, zws); let __hb_276 = { let __hb_57 = { let __hb_12 = mk_fst(a, nat, p_ns, zw); a.mk_eq_typed(nat, __hb_12, zi) }; mk_c_not(a, __hb_57) }; mk_c_imp(a, __hb_275, __hb_276) }; mk_c_forall(a, 3, dw, __hb_427) };
                let eq = { let aw = mk_apply_write_list(a, zm, zws); let lhs = a.mk_app(aw, zi); let rhs = a.mk_app(zm, zi); a.mk_eq_typed(ls4k, lhs, rhs) };
                mk_c_imp(a, hyp, eq)
            };
            let di_d1 = mk_disk_durable_inodes(cp.arena_mut(), d1);
            let pres = { let __hb_424 = { let __hb_273 = vec![(0, dwl, to_c), (1, ty_inode_map(cp.arena_mut()), di_d1), (2, nat, w_oino)]; cp.use_lemma(tr.apply_write_list_preserves_other, awpo_s, vec![], __hb_273)? }; cp.mp(l, __hb_424, hyp_other)? };
            let d1_di = { let __hb_422 = cp.app_eq(di_c, u_d1)?; let __hb_423 = cp_disk_write_proj(cp, ct, tr, w_d, w_tino, nz, w_nsec, 1, C_DISK_DURABLE_INODES)?; cp.trans(__hb_422, __hb_423)? };
            { let __hb_272 = &[{ let __hb_421 = cp.refl(w_oino)?; cp.mk_comb(s_d2, __hb_421)? }, pres, { let __hb_56 = cp.refl(w_oino)?; cp.mk_comb(d1_di, __hb_56)? }]; cp.trans_chain(__hb_272)? }
        };
        let bug_di_oino = { let __hb_420 = &[
            { let __hb_270 = cp.app_eq(di_c, u_bug)?; let __hb_271 = cp.refl(w_oino)?; cp.mk_comb(__hb_270, __hb_271)? },
            { let __hb_268 = cp.app_eq(di_c, u_d4)?; let __hb_269 = cp.refl(w_oino)?; cp.mk_comb(__hb_268, __hb_269)? },
            { let pr = cp_disk_rename_proj(cp, ct, tr, d3, w_dir, w_tmp, w_dir, w_tar, 1, C_DISK_DURABLE_INODES)?; let ro = cp.refl(w_oino)?; cp.mk_comb(pr, ro)? },
            { let __hb_265 = cp.app_eq(di_c, u_d3)?; let __hb_266 = cp.refl(w_oino)?; cp.mk_comb(__hb_265, __hb_266)? },
            { let pr = cp_disk_close_fd_proj(cp, ct, tr, d2, w_fd, 1, C_DISK_DURABLE_INODES)?; let ro = cp.refl(w_oino)?; cp.mk_comb(pr, ro)? },
            d2_di_oino,
        ]; cp.trans_chain(__hb_420)? };
        let cr_sec_oino = {
            let lst_eq = { let __hb_263 = { let __hb_419 = cp.refl(w_oino)?; cp.mk_comb(cr_di_eq, __hb_419)? }; cp.trans(__hb_263, bug_di_oino)? };
            let nth_c = cp.arena_mut().mk_const(crate::godel_switch::C_LIST_NTH, vec![s4k]);
            { let __hb_262 = { let __hb_418 = cp.refl(nz)?; cp.app2_eq(nth_c, lst_eq, __hb_418)? }; cp.trans(__hb_262, p7)? }
        };
        let actual_old = cp_recovery_load_val_some(cp, bv, fr, w_h, w_prev, cr_bug, w_dir, w_tar, w_oino, w_osec, w_ov, cr_dir_tar, cr_sec_oino, p8)?;

        // Contradiction: SOME w_ov = SOME w_nv => w_ov = w_nv => BV64_ZERO = BV64_ONE => FALSE!
        let some_eq = { let __hb_417 = cp.sym(actual_old)?; cp.trans(__hb_417, claimed_new)? };
        let val_eq = { let __hb_416 = cp_opt_some_inj(cp, pc, ver_t, w_ov, w_nv)?; cp.mp(l, __hb_416, some_eq)? };
        let fst_v = cp.arena_mut().mk_const(crate::logic::C_FST, vec![u64_t, p_sb]);
        let ep_eq = { let __hb_415 = &[
            { let __hb_53 = { let __hb_261 = mk_pair(cp.arena_mut(), u64_t, bs, b0, nil_b); cp.fst_pair(l, u64_t, p_sb, b0, __hb_261)? }; cp.sym(__hb_53)? },
            cp.app_eq(fst_v, val_eq)?,
            { let __hb_260 = mk_pair(cp.arena_mut(), u64_t, bs, b0, nil_b); cp.fst_pair(l, u64_t, p_sb, b1, __hb_260)? },
        ]; cp.trans_chain(__hb_415)? };
        let b0_neq_b1 = cp_prove_bv_zero_neq_one(
            cp,
            bv,
            &bv.bv64,
            crate::bv::TY_BV64,
            C_BV64_ZERO,
            C_BV64_ONE,
            crate::bv::C_BV64_OF_NAT,
            crate::bv::C_REP_BV64,
            crate::bv::C_BV64_MOD,
            64,
        )?;
        let fls = cp.not_elim(l, b0_neq_b1, ep_eq)?;
        let _ = d4;
        cp.not_intro(l, claim, fls)
    })
}

/// Negative Control 2 (0 hypotheses): `omit_file_fsync_violates_atomic_write`
/// Refutes the universal claim that omitting `fsync(tmp)` (`BUGGY_OMIT_FILE_FSYNC`) still
/// satisfies `ATOMIC_WRITE_INV`: on a concrete honest witness where `sched_writes = []`,
/// `durable_dir` points to `tmp_ino` whose `durable_inodes[tmp_ino] = []`, so recovery
/// returns `NONE` (neither `SOME old_v` nor `SOME new_v`)!
fn admit_omit_file_fsync_violates_atomic_write(
    core: &mut Core,
    bv: &BvTheoryHashes,
    lc: &ListCombHashes,
    ct: &CoreTypesHashes,
    tr: &TransitionsHashes,
    fr: &FramingHashes,
    pd: &ProtocolDefHashes,
) -> Result<Hash, CombError> {
    let pc = &bv.pc;
    let na = &pc.na;
    let nl = &na.nl;
    let l = &nl.logic;
    admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let u8_t = ty_bv8(cp.arena_mut());
        let u32_t = ty_bv32(cp.arena_mut());
        let u64_t = ty_bv64(cp.arena_mut());
        let d128 = ty_digest128(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let s4k = ty_sector4k(cp.arena_mut());
        let ls4k = ty_list(cp.arena_mut(), s4k);
        let opt_ino = ty_option(cp.arena_mut(), nat);
        let opt_s4k = ty_option(cp.arena_mut(), s4k);
        let fdt = ty_fd_target(cp.arena_mut());
        let dk = ty_dir_key(cp.arena_mut());
        let dmap = ty_dir_map(cp.arena_mut());
        let p_bo = ty_pair(cp.arena_mut(), bs, opt_ino);
        let dw = ty_dirty_write(cp.arena_mut());
        let dwl = ty_list(cp.arena_mut(), dw);
        let dd = ty_dirty_dir(cp.arena_mut());
        let ddl = ty_list(cp.arena_mut(), dd);
        let fe = ty_fail_event(cp.arena_mut());
        let disk = ty_posix_disk(cp.arena_mut());
        let sc = ty_crash_sched(cp.arena_mut());
        let h_ty = ty_hash_fn(cp.arena_mut());
        let ver_t = ty_verified_blk(cp.arena_mut());
        let opt_v = ty_option(cp.arena_mut(), ver_t);
        let p_sb = ty_pair(cp.arena_mut(), u64_t, bs);

        let nz = mk_nat_zero(cp.arena_mut());
        let n1 = mk_nat_suc(cp.arena_mut(), nz);
        let nil_b = mk_nil(cp.arena_mut(), u8_t);
        let nil_dw = mk_nil(cp.arena_mut(), dw);
        let nil_dd = mk_nil(cp.arena_mut(), dd);
        let nil_s4k = mk_nil(cp.arena_mut(), s4k);
        let nil_fe = mk_nil(cp.arena_mut(), fe);

        let vh = cp.arena_mut().mk_fvar(0, h_ty);
        let vprev = cp.arena_mut().mk_fvar(1, d128);
        let vd = cp.arena_mut().mk_fvar(2, disk);
        let vdir = cp.arena_mut().mk_fvar(3, nat);
        let vtmp = cp.arena_mut().mk_fvar(4, bs);
        let vtar = cp.arena_mut().mk_fvar(5, bs);
        let vtino = cp.arena_mut().mk_fvar(6, nat);
        let voino = cp.arena_mut().mk_fvar(7, nat);
        let vfd = cp.arena_mut().mk_fvar(8, u32_t);
        let vosec = cp.arena_mut().mk_fvar(9, s4k);
        let vnsec = cp.arena_mut().mk_fvar(10, s4k);
        let vov = cp.arena_mut().mk_fvar(11, ver_t);
        let vnv = cp.arena_mut().mk_fvar(12, ver_t);

        let claim_body = {
            let a = cp.arena_mut();
            let k_tmp = mk_pair(a, nat, bs, vdir, vtmp);
            let k_tar = mk_pair(a, nat, bs, vdir, vtar);
            let c1 = { let __hb_414 = a.mk_eq_typed(bs, vtmp, vtar); mk_c_not(a, __hb_414) };
            let c2 = { let __hb_413 = a.mk_eq_typed(nat, vtino, voino); mk_c_not(a, __hb_413) };
            let c3 = { let __hb_412 = mk_disk_dirty_writes(a, vd); a.mk_eq_typed(dwl, __hb_412, nil_dw) };
            let c4 = { let __hb_411 = mk_disk_dirty_dirs(a, vd); a.mk_eq_typed(ddl, __hb_411, nil_dd) };
            let c5 = { let de = mk_disk_dir_entries(a, vd); let lhs = a.mk_app(de, k_tmp); let rhs = mk_some(a, nat, vtino); a.mk_eq_typed(opt_ino, lhs, rhs) };
            let c6 = { let dd0 = mk_disk_durable_dir(a, vd); let lhs = a.mk_app(dd0, k_tar); let rhs = mk_some(a, nat, voino); a.mk_eq_typed(opt_ino, lhs, rhs) };
            let c7 = { let di0 = mk_disk_durable_inodes(a, vd); let lst = a.mk_app(di0, voino); let lhs = mk_list_nth(a, s4k, lst, nz); let rhs = mk_some(a, s4k, vosec); a.mk_eq_typed(opt_s4k, lhs, rhs) };
            let c8 = { let __hb_403 = { let __hb_256 = mk_sector4k_to_bytes(a, vosec); mk_verify_disk_blk(a, vh, vprev, __hb_256) }; let __hb_404 = mk_some(a, ver_t, vov); a.mk_eq_typed(opt_v, __hb_403, __hb_404) };
            let c9 = { let __hb_401 = { let __hb_255 = mk_sector4k_to_bytes(a, vnsec); mk_verify_disk_blk(a, vh, vprev, __hb_255) }; let __hb_402 = mk_some(a, ver_t, vnv); a.mk_eq_typed(opt_v, __hb_401, __hb_402) };
            let buggy = mk_buggy_omit_file_fsync(a, vd, vtino, vnsec, vfd, vdir, vtmp, vtar);
            let g = mk_atomic_write_inv(a, vh, vprev, buggy, vdir, vtar, vov, vnv);
            let mut acc = g;
            for p in [c9, c8, c7, c6, c5, c4, c3, c2, c1] {
                acc = mk_c_imp(a, p, acc);
            }
            acc
        };
        let vars = [
            (0, h_ty), (1, d128), (2, disk), (3, nat), (4, bs), (5, bs),
            (6, nat), (7, nat), (8, u32_t), (9, s4k), (10, s4k), (11, ver_t), (12, ver_t),
        ];
        let claim = {
            let a = cp.arena_mut();
            let mut cur = claim_body;
            for &(vid, ty) in vars.iter().rev() {
                cur = mk_c_forall(a, vid, ty, cur);
            }
            cur
        };
        let h_claim = cp.assume(claim);

        // Concrete witness (same as negative control 1: durable_inodes w_d w_tino = []!)
        let w_h = { let __hb_400 = mk_digest128_zero(cp.arena_mut()); mk_lam(cp.arena_mut(), 50, bs, __hb_400) };
        let w_prev = mk_digest128_zero(cp.arena_mut());
        let w_dir = nz;
        let w_tar = nil_b;
        let w_tmp = { let __hb_399 = mk_bv8_zero(cp.arena_mut()); mk_cons(cp.arena_mut(), u8_t, __hb_399, nil_b) };
        let w_oino = nz;
        let w_tino = n1;
        let w_fd = mk_bv32_of_nat(cp.arena_mut(), nz);
        let b0 = mk_bv64_zero(cp.arena_mut());
        let b1 = mk_bv64_one(cp.arena_mut());
        let w_ov = {
            let a = cp.arena_mut();
            { let __hb_398 = mk_pair(a, u64_t, bs, b0, nil_b); mk_pair(a, u64_t, p_sb, b0, __hb_398) }
        };
        let w_nv = {
            let a = cp.arena_mut();
            { let __hb_397 = mk_pair(a, u64_t, bs, b0, nil_b); mk_pair(a, u64_t, p_sb, b1, __hb_397) }
        };
        let w_osec = {
            let a = cp.arena_mut();
            { let __hb_396 = mk_encode_disk_blk(a, w_h, b0, b0, w_prev, nil_b); mk_bytes_to_sector4k(a, __hb_396) }
        };
        let w_nsec = {
            let a = cp.arena_mut();
            { let __hb_395 = mk_encode_disk_blk(a, w_h, b1, b0, w_prev, nil_b); mk_bytes_to_sector4k(a, __hb_395) }
        };
        let w_k_tmp = mk_pair(cp.arena_mut(), nat, bs, w_dir, w_tmp);
        let w_k_tar = mk_pair(cp.arena_mut(), nat, bs, w_dir, w_tar);
        let w_inodes = {
            let a = cp.arena_mut();
            let vi = a.mk_fvar(51, nat);
            let lst_old = mk_cons(a, s4k, w_osec, nil_s4k);
            { let __hb_394 = { let __hb_254 = a.mk_eq_typed(nat, vi, w_oino); mk_c_cond(a, ls4k, __hb_254, lst_old, nil_s4k) }; mk_lam(a, 51, nat, __hb_394) }
        };
        let w_dir_entries = {
            let a = cp.arena_mut();
            let vk = a.mk_fvar(52, dk);
            { let __hb_393 = { let __hb_251 = a.mk_eq_typed(dk, vk, w_k_tmp); let __hb_252 = mk_some(a, nat, w_tino); let __hb_253 = mk_some(a, nat, w_oino); mk_c_cond(a, opt_ino, __hb_251, __hb_252, __hb_253) }; mk_lam(a, 52, dk, __hb_393) }
        };
        let w_durable_dir = { let __hb_392 = mk_some(cp.arena_mut(), nat, w_oino); mk_lam(cp.arena_mut(), 52, dk, __hb_392) };
        let w_open_fds = { let __hb_391 = mk_none(cp.arena_mut(), fdt); cp.arena_mut().mk_abs(u32_t, __hb_391) };
        let d_vals = [w_inodes, w_inodes, nil_dw, w_dir_entries, w_durable_dir, nil_dd, w_open_fds, nil_fe];
        let w_d = mk_posix_disk(cp.arena_mut(), d_vals[0], d_vals[1], d_vals[2], d_vals[3], d_vals[4], d_vals[5], d_vals[6], d_vals[7]);
        let ftys = disk_field_tys(cp.arena_mut());

        let mut inst = h_claim;
        for t in [w_h, w_prev, w_d, w_dir, w_tmp, w_tar, w_tino, w_oino, w_fd, w_osec, w_nsec, w_ov, w_nv] {
            inst = cp.forall_elim(l, inst, t)?;
        }
        let p1 = { let __hb_390 = mk_bv8_zero(cp.arena_mut()); cp_list_cons_neq_nil(cp, nl, u8_t, __hb_390, nil_b)? };
        let p2 = cp.nat_suc_neq_zero(nl, nz);
        let p3 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 2, C_MK_POSIX_DISK, C_DISK_DIRTY_WRITES, &ftys, &d_vals)?;
        let p4 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 5, C_MK_POSIX_DISK, C_DISK_DIRTY_DIRS, &ftys, &d_vals)?;
        let p5 = {
            let pr = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 3, C_MK_POSIX_DISK, C_DISK_DIR_ENTRIES, &ftys, &d_vals)?;
            let s1 = { let __hb_389 = cp.refl(w_k_tmp)?; cp.mk_comb(pr, __hb_389)? };
            let s2 = cp.beta(w_dir_entries, w_k_tmp)?;
            let (_, _, s2_rhs) = cp.arena().dest_eq(s2.concl)?;
            let (ca, el) = crate::logic::dest_app(cp.arena(), s2_rhs)?;
            let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
            let s3 = cp_cond_refl(cp, l, opt_ino, w_k_tmp, th, el)?;
            cp.trans_chain(&[s1, s2, s3])?
        };
        let p6 = {
            let pr = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 4, C_MK_POSIX_DISK, C_DISK_DURABLE_DIR, &ftys, &d_vals)?;
            let s1 = { let __hb_388 = cp.refl(w_k_tar)?; cp.mk_comb(pr, __hb_388)? };
            let s2 = cp.beta(w_durable_dir, w_k_tar)?;
            cp.trans(s1, s2)?
        };
        let p7 = {
            let pr = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 1, C_MK_POSIX_DISK, C_DISK_DURABLE_INODES, &ftys, &d_vals)?;
            let s1 = { let __hb_387 = cp.refl(w_oino)?; cp.mk_comb(pr, __hb_387)? };
            let s2 = cp.beta(w_inodes, w_oino)?;
            let (_, _, s2_rhs) = cp.arena().dest_eq(s2.concl)?;
            let (ca, el) = crate::logic::dest_app(cp.arena(), s2_rhs)?;
            let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
            let s3 = cp_cond_refl(cp, l, ls4k, w_oino, th, el)?;
            let lst_eq = cp.trans_chain(&[s1, s2, s3])?;
            let nth_c = cp.arena_mut().mk_const(crate::godel_switch::C_LIST_NTH, vec![s4k]);
            let n1_th = { let __hb_386 = cp.refl(nz)?; cp.app2_eq(nth_c, lst_eq, __hb_386)? };
            let n2_th = cp_list_nth_cons_zero(cp, na, s4k, w_osec, nil_s4k)?;
            cp.trans(n1_th, n2_th)?
        };
        let p8 = cp_verify_encoded_empty_sector4k(cp, bv, lc, ct, fr, w_h, b0, b0, w_prev)?;
        let p9 = cp_verify_encoded_empty_sector4k(cp, bv, lc, ct, fr, w_h, b1, b0, w_prev)?;

        let mut inv_th = inst;
        for p in [p1, p2, p3, p4, p5, p6, p7, p8, p9] {
            inv_th = cp.mp(l, inv_th, p)?;
        }

        let buggy = mk_buggy_omit_file_fsync(cp.arena_mut(), w_d, w_tino, w_nsec, w_fd, w_dir, w_tmp, w_tar);
        let (sched_empty, hon_empty) = cp_mk_empty_honest_sched(cp, bv, ct)?;
        let aw_s = {
            let a = cp.arena_mut();
            let zh = a.mk_fvar(0, h_ty);
            let zp = a.mk_fvar(1, d128);
            let zd = a.mk_fvar(2, disk);
            let zdr = a.mk_fvar(3, nat);
            let zn = a.mk_fvar(4, bs);
            let zov = a.mk_fvar(5, ver_t);
            let znv = a.mk_fvar(6, ver_t);
            let zsc = a.mk_fvar(7, sc);
            let lhs = mk_atomic_write_inv(a, zh, zp, zd, zdr, zn, zov, znv);
            let cr = mk_crash_step(a, zd, zsc);
            let ld = mk_recovery_load_val(a, zh, zp, cr, zdr, zn);
            let dj = { let __hb_384 = { let __hb_250 = mk_some(a, ver_t, zov); a.mk_eq_typed(opt_v, ld, __hb_250) }; let __hb_385 = { let __hb_249 = mk_some(a, ver_t, znv); a.mk_eq_typed(opt_v, ld, __hb_249) }; mk_c_or(a, __hb_384, __hb_385) };
            let rhs = { let __hb_383 = { let __hb_248 = mk_honest_drive(a, zsc); mk_c_imp(a, __hb_248, dj) }; mk_c_forall(a, 7, sc, __hb_383) };
            a.mk_eq_typed(b, lhs, rhs)
        };
        let u_aw = cp.use_lemma(
            pd.atomic_write_inv_unfold,
            aw_s,
            vec![],
            vec![(0, h_ty, w_h), (1, d128, w_prev), (2, disk, buggy), (3, nat, w_dir), (4, bs, w_tar), (5, ver_t, w_ov), (6, ver_t, w_nv)],
        )?;
        let claimed_disj = { let __hb_382 = { let __hb_247 = cp.eq_mp(u_aw, inv_th)?; cp.forall_elim(l, __hb_247, sched_empty)? }; cp.mp(l, __hb_382, hon_empty)? };

        // Show RECOVERY_LOAD_VAL on CRASH_STEP buggy sched_empty is NONE!
        let cr_bug = mk_crash_step(cp.arena_mut(), buggy, sched_empty);
        let d1 = mk_atomic_write_d1(cp.arena_mut(), w_d, w_tino, w_nsec);
        let d_cl = mk_disk_close_fd(cp.arena_mut(), d1, w_fd);
        let d_rn = mk_disk_rename(cp.arena_mut(), d_cl, w_dir, w_tmp, w_dir, w_tar);
        let u_bug = {
            let s = {
                let a = cp.arena_mut();
                let zd = a.mk_fvar(0, disk);
                let zi = a.mk_fvar(1, nat);
                let zs = a.mk_fvar(2, s4k);
                let zf = a.mk_fvar(3, u32_t);
                let zdr = a.mk_fvar(4, nat);
                let ztm = a.mk_fvar(5, bs);
                let zta = a.mk_fvar(6, bs);
                let lhs = mk_buggy_omit_file_fsync(a, zd, zi, zs, zf, zdr, ztm, zta);
                let x1 = mk_atomic_write_d1(a, zd, zi, zs);
                let xcl = mk_disk_close_fd(a, x1, zf);
                let xrn = mk_disk_rename(a, xcl, zdr, ztm, zdr, zta);
                let rhs = mk_disk_fsync_dir(a, xrn, zdr);
                a.mk_eq_typed(disk, lhs, rhs)
            };
            cp.use_lemma(
                pd.buggy_omit_file_fsync_unfold,
                s,
                vec![],
                vec![(0, disk, w_d), (1, nat, w_tino), (2, s4k, w_nsec), (3, u32_t, w_fd), (4, nat, w_dir), (5, bs, w_tmp), (6, bs, w_tar)],
            )?
        };
        let u_d1 = {
            let s = {
                let a = cp.arena_mut();
                let zd = a.mk_fvar(0, disk);
                let zi = a.mk_fvar(1, nat);
                let zs = a.mk_fvar(2, s4k);
                { let __hb_380 = mk_atomic_write_d1(a, zd, zi, zs); let __hb_381 = mk_disk_write_sector(a, zd, zi, nz, zs); a.mk_eq_typed(disk, __hb_380, __hb_381) }
            };
            cp.use_lemma(pd.atomic_write_d1_unfold, s, vec![], vec![(0, disk, w_d), (1, nat, w_tino), (2, s4k, w_nsec)])?
        };
        let ddir_c = cp.arena_mut().mk_const0(C_DISK_DURABLE_DIR);
        let di_c = cp.arena_mut().mk_const0(C_DISK_DURABLE_INODES);
        let de_c = cp.arena_mut().mk_const0(C_DISK_DIR_ENTRIES);
        let dd_c = cp.arena_mut().mk_const0(C_DISK_DIRTY_DIRS);

        // Crash step with sched_empty preserves durable_dir and durable_inodes of buggy
        let (cr_ddir_eq, cr_di_eq) = {
            let build_cs_vals = |a: &mut HolArena, zd: TermId, zs: TermId| -> [TermId; 8] {
                let vw = a.mk_fvar(3, dw);
                let ve = a.mk_fvar(4, dd);
                let idw = { let __hb_379 = { let __hb_246 = mk_disk_dirty_writes(a, zd); mk_list_mem(a, dw, vw, __hb_246) }; mk_lam(a, 3, dw, __hb_379) };
                let fw = { let __hb_378 = mk_sched_writes(a, zs); mk_list_filter(a, dw, idw, __hb_378) };
                let di1 = { let __hb_377 = mk_disk_durable_inodes(a, zd); mk_apply_crash_writes(a, zs, __hb_377, fw) };
                let di2 = mk_apply_lying_corrupt(a, zs, di1);
                let idd = { let __hb_376 = { let __hb_245 = mk_disk_dirty_dirs(a, zd); mk_list_mem(a, dd, ve, __hb_245) }; mk_lam(a, 4, dd, __hb_376) };
                let dds = { let __hb_375 = mk_sched_dirs(a, zs); mk_list_filter(a, dd, idd, __hb_375) };
                let dd1 = { let __hb_374 = mk_disk_durable_dir(a, zd); mk_apply_dir_list(a, __hb_374, dds) };
                let efds = { let __hb_373 = mk_none(a, fdt); a.mk_abs(u32_t, __hb_373) };
                [di2, di2, nil_dw, dd1, dd1, nil_dd, efds, mk_disk_fault_log(a, zd)]
            };
            let cs_s = {
                let a = cp.arena_mut();
                let zd = a.mk_fvar(0, disk);
                let zs = a.mk_fvar(1, sc);
                let vs = build_cs_vals(a, zd, zs);
                { let __hb_371 = mk_crash_step(a, zd, zs); let __hb_372 = mk_posix_disk(a, vs[0], vs[1], vs[2], vs[3], vs[4], vs[5], vs[6], vs[7]); a.mk_eq_typed(disk, __hb_371, __hb_372) }
            };
            let u = cp.use_lemma(tr.crash_step_unfold, cs_s, vec![], vec![(0, disk, buggy), (1, sc, sched_empty)])?;
            let vals = build_cs_vals(cp.arena_mut(), buggy, sched_empty);
            let sc_ftys = [
                dwl,
                ty_fun_many(cp.arena_mut(), &[nat, nat, nat], b),
                ty_fun_many(cp.arena_mut(), &[nat, nat], nat),
                ty_fun_many(cp.arena_mut(), &[nat, nat], nat),
                ddl,
                ty_fun_many(cp.arena_mut(), &[nat, nat], opt_s4k),
            ];
            let sc_vals = {
                let a = cp.arena_mut();
                [
                    nil_dw,
                    { let __hb_370 = mk_c_false(a); mk_lam_many(a, &[(50, nat), (51, nat), (52, nat)], __hb_370) },
                    mk_lam_many(a, &[(50, nat), (51, nat)], nz),
                    mk_lam_many(a, &[(50, nat), (51, nat)], nz),
                    nil_dd,
                    { let __hb_369 = mk_none(a, s4k); mk_lam_many(a, &[(50, nat), (51, nat)], __hb_369) },
                ]
            };
            let sd_nil = cp_rec_proj_mk(cp, &ct.crash_sched_rec, 4, C_MK_CRASH_SCHED, C_SCHED_DIRS, &sc_ftys, &sc_vals)?;
            let idd = {
                let a = cp.arena_mut();
                let ve = a.mk_fvar(4, dd);
                { let __hb_368 = { let __hb_244 = mk_disk_dirty_dirs(a, buggy); mk_list_mem(a, dd, ve, __hb_244) }; mk_lam(a, 4, dd, __hb_368) }
            };
            let flt_dd_c = cp.arena_mut().mk_const(C_LIST_FILTER, vec![dd]);
            let dds_nil = { let __hb_242 = { let __hb_367 = cp.refl(idd)?; cp.app2_eq(flt_dd_c, __hb_367, sd_nil)? }; let __hb_243 = cp_filter_nil(cp, lc, dd, idd)?; cp.trans(__hb_242, __hb_243)? };
            let adl_c = cp.arena_mut().mk_const0(C_APPLY_DIR_LIST);
            let ddir_bug = mk_disk_durable_dir(cp.arena_mut(), buggy);
            let adn_s = {
                let a = cp.arena_mut();
                let zdm = a.mk_fvar(0, dmap);
                { let __hb_366 = mk_apply_dir_list(a, zdm, nil_dd); a.mk_eq_typed(dmap, __hb_366, zdm) }
            };
            let dd_eq = { let __hb_365 = &[
                cp.app_eq(ddir_c, u)?,
                cp_rec_proj_mk(cp, &ct.posix_disk_rec, 4, C_MK_POSIX_DISK, C_DISK_DURABLE_DIR, &ftys, &vals)?,
                { let __hb_241 = cp.refl(ddir_bug)?; cp.app2_eq(adl_c, __hb_241, dds_nil)? },
                cp.use_lemma(tr.apply_dir_list_nil, adn_s, vec![], vec![(0, dmap, ddir_bug)])?,
            ]; cp.trans_chain(__hb_365)? };
            let sw_nil = cp_rec_proj_mk(cp, &ct.crash_sched_rec, 0, C_MK_CRASH_SCHED, C_SCHED_WRITES, &sc_ftys, &sc_vals)?;
            let idw = {
                let a = cp.arena_mut();
                let vw = a.mk_fvar(3, dw);
                { let __hb_364 = { let __hb_240 = mk_disk_dirty_writes(a, buggy); mk_list_mem(a, dw, vw, __hb_240) }; mk_lam(a, 3, dw, __hb_364) }
            };
            let flt_dw_c = cp.arena_mut().mk_const(C_LIST_FILTER, vec![dw]);
            let fw_nil = { let __hb_238 = { let __hb_363 = cp.refl(idw)?; cp.app2_eq(flt_dw_c, __hb_363, sw_nil)? }; let __hb_239 = cp_filter_nil(cp, lc, dw, idw)?; cp.trans(__hb_238, __hb_239)? };
            let alch_s = {
                let a = cp.arena_mut();
                let zs = a.mk_fvar(0, sc);
                let zm = { let __hb_362 = ty_inode_map(a); a.mk_fvar(1, __hb_362) };
                { let im = ty_inode_map(a); let h0 = mk_honest_drive(a, zs); let lhs = mk_apply_lying_corrupt(a, zs, zm); let eq = a.mk_eq_typed(im, lhs, zm); mk_c_imp(a, h0, eq) }
            };
            let di1_tm = {
                let a = cp.arena_mut();
                let fw = { let __hb_359 = mk_sched_writes(a, sched_empty); mk_list_filter(a, dw, idw, __hb_359) };
                { let __hb_358 = mk_disk_durable_inodes(a, buggy); mk_apply_crash_writes(a, sched_empty, __hb_358, fw) }
            };
            let rem_lc = { let __hb_357 = { let __hb_236 = vec![(0, sc, sched_empty), (1, ty_inode_map(cp.arena_mut()), di1_tm)]; cp.use_lemma(tr.apply_lying_corrupt_honest, alch_s, vec![], __hb_236)? }; cp.mp(
                l,__hb_357,
                hon_empty,
            )? };
            let acw_c = cp.arena_mut().mk_const0(C_APPLY_CRASH_WRITES);
            let di_bug = mk_disk_durable_inodes(cp.arena_mut(), buggy);
            let acn_s = {
                let a = cp.arena_mut();
                let zs = a.mk_fvar(0, sc);
                let zm = { let __hb_356 = ty_inode_map(a); a.mk_fvar(1, __hb_356) };
                { let im = ty_inode_map(a); let lhs = mk_apply_crash_writes(a, zs, zm, nil_dw); a.mk_eq_typed(im, lhs, zm) }
            };
            let di_eq = { let __hb_354 = &[
                cp.app_eq(di_c, u)?,
                cp_rec_proj_mk(cp, &ct.posix_disk_rec, 1, C_MK_POSIX_DISK, C_DISK_DURABLE_INODES, &ftys, &vals)?,
                rem_lc,
                { let __hb_234 = &[cp.refl(sched_empty)?, cp.refl(di_bug)?, fw_nil]; cp.app_many_eq(acw_c, __hb_234)? },
                { let __hb_233 = vec![(0, sc, sched_empty), (1, ty_inode_map(cp.arena_mut()), di_bug)]; cp.use_lemma(tr.apply_crash_writes_nil, acn_s, vec![], __hb_233)? },
            ]; cp.trans_chain(__hb_354)? };
            (dd_eq, di_eq)
        };

        // durable_inodes buggy w_tino = durable_inodes w_d w_tino = []
        let cr_tino_none = {
            let bug_di = { let __hb_353 = &[
                cp.app_eq(di_c, u_bug)?,
                cp_disk_fsync_dir_proj(cp, ct, tr, d_rn, w_dir, 1, C_DISK_DURABLE_INODES)?,
                cp_disk_rename_proj(cp, ct, tr, d_cl, w_dir, w_tmp, w_dir, w_tar, 1, C_DISK_DURABLE_INODES)?,
                cp_disk_close_fd_proj(cp, ct, tr, d1, w_fd, 1, C_DISK_DURABLE_INODES)?,
                cp.app_eq(di_c, u_d1)?,
                cp_disk_write_proj(cp, ct, tr, w_d, w_tino, nz, w_nsec, 1, C_DISK_DURABLE_INODES)?,
                cp_rec_proj_mk(cp, &ct.posix_disk_rec, 1, C_MK_POSIX_DISK, C_DISK_DURABLE_INODES, &ftys, &d_vals)?,
            ]; cp.trans_chain(__hb_353)? };
            let s1 = { let __hb_351 = cp.trans(cr_di_eq, bug_di)?; let __hb_352 = cp.refl(w_tino)?; cp.mk_comb(__hb_351, __hb_352)? };
            let s2 = cp.beta(w_inodes, w_tino)?;
            let (_, _, s2_rhs) = cp.arena().dest_eq(s2.concl)?;
            let (ca, el) = crate::logic::dest_app(cp.arena(), s2_rhs)?;
            let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
            let s3 = cp_cond_of_false(cp, l, ls4k, p2, th, el)?;
            let lst_nil = cp.trans_chain(&[s1, s2, s3])?;
            let nth_c = cp.arena_mut().mk_const(crate::godel_switch::C_LIST_NTH, vec![s4k]);
            let n1_th = { let __hb_350 = cp.refl(nz)?; cp.app2_eq(nth_c, lst_nil, __hb_350)? };
            let n2_th = cp_list_nth_nil(cp, na, s4k, nz)?;
            cp.trans(n1_th, n2_th)?
        };

        // durable_dir buggy w_k_tar = SOME w_tino (fsync_dir committed the rename!)
        let some_tino = mk_some(cp.arena_mut(), nat, w_tino);
        let none_ino = mk_none(cp.arena_mut(), nat);
        let p_tar = mk_pair(cp.arena_mut(), bs, opt_ino, w_tar, some_tino);
        let p_tmp = mk_pair(cp.arena_mut(), bs, opt_ino, w_tmp, none_ino);
        let e_tar = mk_pair(cp.arena_mut(), nat, p_bo, w_dir, p_tar);
        let e_tmp = mk_pair(cp.arena_mut(), nat, p_bo, w_dir, p_tmp);
        let c_tmp = mk_cons(cp.arena_mut(), dd, e_tmp, nil_dd);
        let two_dd = mk_cons(cp.arena_mut(), dd, e_tar, c_tmp);
        let rn_dd = {
            let d_cl_de = { let __hb_349 = &[
                cp_disk_close_fd_proj(cp, ct, tr, d1, w_fd, 3, C_DISK_DIR_ENTRIES)?,
                cp.app_eq(de_c, u_d1)?,
                cp_disk_write_proj(cp, ct, tr, w_d, w_tino, nz, w_nsec, 3, C_DISK_DIR_ENTRIES)?,
            ]; cp.trans_chain(__hb_349)? };
            let d_cl_dd = { let __hb_348 = &[
                cp_disk_close_fd_proj(cp, ct, tr, d1, w_fd, 5, C_DISK_DIRTY_DIRS)?,
                cp.app_eq(dd_c, u_d1)?,
                cp_disk_write_proj(cp, ct, tr, w_d, w_tino, nz, w_nsec, 5, C_DISK_DIRTY_DIRS)?,
                p4,
            ]; cp.trans_chain(__hb_348)? };
            let src_eq = { let __hb_232 = { let __hb_347 = cp.refl(w_k_tmp)?; cp.mk_comb(d_cl_de, __hb_347)? }; cp.trans(__hb_232, p5)? };
            let p_bo_c = cp.arena_mut().mk_const(C_PAIR, vec![bs, opt_ino]);
            let p_nbo_c = cp.arena_mut().mk_const(C_PAIR, vec![nat, p_bo]);
            let e_tar_eq = { let __hb_345 = cp.refl(w_dir)?; let __hb_346 = { let __hb_231 = cp.refl(w_tar)?; cp.app2_eq(p_bo_c, __hb_231, src_eq)? }; cp.app2_eq(p_nbo_c, __hb_345, __hb_346)? };
            let cons_dd = cp.arena_mut().mk_const(C_CONS, vec![dd]);
            let two_eq = { let __hb_344 = cp.refl(c_tmp)?; cp.app2_eq(cons_dd, e_tar_eq, __hb_344)? };
            let app_dd = cp.arena_mut().mk_const(C_APPEND, vec![dd]);
            { let __hb_343 = &[
                cp_disk_rename_proj(cp, ct, tr, d_cl, w_dir, w_tmp, w_dir, w_tar, 5, C_DISK_DIRTY_DIRS)?,
                cp.app2_eq(app_dd, d_cl_dd, two_eq)?,
                cp_append_nil(cp, nl, dd, two_dd)?,
            ]; cp.trans_chain(__hb_343)? }
        };
        let cr_dir_tar = {
            let is_dir = {
                let a = cp.arena_mut();
                let ve = a.mk_fvar(2, dd);
                { let __hb_342 = { let __hb_230 = mk_fst(a, nat, p_bo, ve); a.mk_eq_typed(nat, __hb_230, w_dir) }; mk_lam(a, 2, dd, __hb_342) }
            };
            let f_etar = cp.fst_pair(l, nat, p_bo, w_dir, p_tar)?;
            let f_etmp = cp.fst_pair(l, nat, p_bo, w_dir, p_tmp)?;
            let flt_dd_c = cp.arena_mut().mk_const(C_LIST_FILTER, vec![dd]);
            let cons_dd_c = cp.arena_mut().mk_const(C_CONS, vec![dd]);
            let flt_is_dir = {
                let s1 = { let __hb_341 = cp.refl(is_dir)?; cp.app2_eq(flt_dd_c, __hb_341, rn_dd)? };
                let s2 = cp_filter_cons(cp, lc, dd, is_dir, e_tar, c_tmp)?;
                let t1 = { let __hb_340 = cp.beta(is_dir, e_tar)?; cp.eq_mp_rev(__hb_340, f_etar)? };
                let (_, _, s2_rhs) = cp.arena().dest_eq(s2.concl)?;
                let (ca, el) = crate::logic::dest_app(cp.arena(), s2_rhs)?;
                let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
                let s3 = cp_cond_of_true(cp, l, ddl, t1, th, el)?;
                let s4a = cp_filter_cons(cp, lc, dd, is_dir, e_tmp, nil_dd)?;
                let t2 = { let __hb_339 = cp.beta(is_dir, e_tmp)?; cp.eq_mp_rev(__hb_339, f_etmp)? };
                let (_, _, s4a_rhs) = cp.arena().dest_eq(s4a.concl)?;
                let (ca2, el2) = crate::logic::dest_app(cp.arena(), s4a_rhs)?;
                let (_, th2) = crate::logic::dest_app(cp.arena(), ca2)?;
                let s4b = cp_cond_of_true(cp, l, ddl, t2, th2, el2)?;
                let fnil = cp_filter_nil(cp, lc, dd, is_dir)?;
                let cons_etmp = cp.arena_mut().mk_app(cons_dd_c, e_tmp);
                let s4 = { let __hb_338 = &[s4a, s4b, cp.app_eq(cons_etmp, fnil)?]; cp.trans_chain(__hb_338)? };
                let cons_etar = cp.arena_mut().mk_app(cons_dd_c, e_tar);
                { let __hb_337 = &[s1, s2, s3, cp.app_eq(cons_etar, s4)?]; cp.trans_chain(__hb_337)? }
            };
            let adl_c = cp.arena_mut().mk_const0(C_APPLY_DIR_LIST);
            let ddir_rn = mk_disk_durable_dir(cp.arena_mut(), d_rn);
            let adc_s = {
                let ar = cp.arena_mut();
                let zdm = ar.mk_fvar(0, dmap);
                let zh = ar.mk_fvar(2, dd);
                let zt = ar.mk_fvar(3, ddl);
                let zk = ar.mk_fvar(5, dk);
                let hd = mk_fst(ar, nat, p_bo, zh);
                let hr = mk_snd(ar, nat, p_bo, zh);
                let hn = mk_fst(ar, bs, opt_ino, hr);
                let hv = mk_snd(ar, bs, opt_ino, hr);
                let hk = mk_pair(ar, nat, bs, hd, hn);
                let dm1 = { let __hb_336 = { let __hb_228 = ar.mk_eq_typed(dk, zk, hk); let __hb_229 = ar.mk_app(zdm, zk); mk_c_cond(ar, opt_ino, __hb_228, hv, __hb_229) }; mk_lam(ar, 5, dk, __hb_336) };
                { let __hb_334 = { let __hb_227 = mk_cons(ar, dd, zh, zt); mk_apply_dir_list(ar, zdm, __hb_227) }; let __hb_335 = mk_apply_dir_list(ar, dm1, zt); ar.mk_eq_typed(dmap, __hb_334, __hb_335) }
            };
            let s1 = cp.use_lemma(tr.apply_dir_list_cons, adc_s, vec![], vec![(0, dmap, ddir_rn), (2, dd, e_tar), (3, ddl, c_tmp)])?;
            let (_, _, s1_rhs) = cp.arena().dest_eq(s1.concl)?;
            let (adl_dm1, _) = crate::logic::dest_app(cp.arena(), s1_rhs)?;
            let (_, dm1) = crate::logic::dest_app(cp.arena(), adl_dm1)?;
            let s2 = cp.use_lemma(tr.apply_dir_list_cons, adc_s, vec![], vec![(0, dmap, dm1), (2, dd, e_tmp), (3, ddl, nil_dd)])?;
            let (_, _, s2_rhs) = cp.arena().dest_eq(s2.concl)?;
            let (adl_dm2, _) = crate::logic::dest_app(cp.arena(), s2_rhs)?;
            let (_, dm2) = crate::logic::dest_app(cp.arena(), adl_dm2)?;
            let adn_s = {
                let ar = cp.arena_mut();
                let zdm = ar.mk_fvar(0, dmap);
                { let __hb_333 = mk_apply_dir_list(ar, zdm, nil_dd); ar.mk_eq_typed(dmap, __hb_333, zdm) }
            };
            let s3 = cp.use_lemma(tr.apply_dir_list_nil, adn_s, vec![], vec![(0, dmap, dm2)])?;
            let full_map = { let __hb_332 = &[
                cr_ddir_eq,
                cp.app_eq(ddir_c, u_bug)?,
                cp_disk_fsync_dir_proj(cp, ct, tr, d_rn, w_dir, 4, C_DISK_DURABLE_DIR)?,
                { let __hb_226 = cp.refl(ddir_rn)?; cp.app2_eq(adl_c, __hb_226, flt_is_dir)? },
                s1,
                s2,
                s3,
            ]; cp.trans_chain(__hb_332)? };
            let app1 = { let __hb_331 = cp.refl(w_k_tar)?; cp.mk_comb(full_map, __hb_331)? };
            let b_dm2 = cp.beta(dm2, w_k_tar)?;
            let (_, _, b2_rhs) = cp.arena().dest_eq(b_dm2.concl)?;
            let (ca2, el2) = crate::logic::dest_app(cp.arena(), b2_rhs)?;
            let (ca2b, th2) = crate::logic::dest_app(cp.arena(), ca2)?;
            let (_, cond2) = crate::logic::dest_app(cp.arena(), ca2b)?;
            let k_tmp_neq_tar = {
                let eq_k = cp.arena_mut().mk_eq_typed(dk, w_k_tmp, w_k_tar);
                let h = cp.assume(eq_k);
                let snd_k = cp.arena_mut().mk_const(crate::logic::C_SND, vec![nat, bs]);
                let eq_n = { let __hb_330 = &[
                    { let __hb_225 = cp.snd_pair(l, nat, bs, w_dir, w_tmp)?; cp.sym(__hb_225)? },
                    cp.app_eq(snd_k, h)?,
                    cp.snd_pair(l, nat, bs, w_dir, w_tar)?,
                ]; cp.trans_chain(__hb_330)? };
                { let __hb_329 = cp.not_elim(l, p1, eq_n)?; cp.not_intro(l, eq_k, __hb_329)? }
            };
            let not_c2 = {
                let h = cp.assume(cond2);
                let r_tmp = cp.snd_pair(l, nat, p_bo, w_dir, p_tmp)?;
                let fst_bo = cp.arena_mut().mk_const(crate::logic::C_FST, vec![bs, opt_ino]);
                let n_tmp = { let __hb_327 = cp.app_eq(fst_bo, r_tmp)?; let __hb_328 = cp.fst_pair(l, bs, opt_ino, w_tmp, none_ino)?; cp.trans(__hb_327, __hb_328)? };
                let pair_nb = cp.arena_mut().mk_const(C_PAIR, vec![nat, bs]);
                let ek_tmp = cp.app2_eq(pair_nb, f_etmp, n_tmp)?;
                let fls = { let __hb_326 = { let __hb_224 = cp.trans(h, ek_tmp)?; cp.sym(__hb_224)? }; cp.not_elim(l, k_tmp_neq_tar, __hb_326)? };
                cp.not_intro(l, cond2, fls)?
            };
            let eval2 = cp_cond_of_false(cp, l, opt_ino, not_c2, th2, el2)?;
            let b_dm1 = cp.beta(dm1, w_k_tar)?;
            let (_, _, b1_rhs) = cp.arena().dest_eq(b_dm1.concl)?;
            let (ca1, el1) = crate::logic::dest_app(cp.arena(), b1_rhs)?;
            let (_, th1) = crate::logic::dest_app(cp.arena(), ca1)?;
            let r_tar = cp.snd_pair(l, nat, p_bo, w_dir, p_tar)?;
            let fst_bo = cp.arena_mut().mk_const(crate::logic::C_FST, vec![bs, opt_ino]);
            let snd_bo = cp.arena_mut().mk_const(crate::logic::C_SND, vec![bs, opt_ino]);
            let n_tar = { let __hb_324 = cp.app_eq(fst_bo, r_tar)?; let __hb_325 = cp.fst_pair(l, bs, opt_ino, w_tar, some_tino)?; cp.trans(__hb_324, __hb_325)? };
            let pair_nb = cp.arena_mut().mk_const(C_PAIR, vec![nat, bs]);
            let ek_tar = cp.app2_eq(pair_nb, f_etar, n_tar)?;
            let eval1 = { let __hb_323 = cp.sym(ek_tar)?; cp_cond_of_true(cp, l, opt_ino, __hb_323, th1, el1)? };
            let v_tar = { let __hb_321 = cp.app_eq(snd_bo, r_tar)?; let __hb_322 = cp.snd_pair(l, bs, opt_ino, w_tar, some_tino)?; cp.trans(__hb_321, __hb_322)? };
            cp.trans_chain(&[app1, b_dm2, eval2, b_dm1, eval1, v_tar])?
        };

        let actual_none = cp_recovery_load_val_empty(cp, bv, fr, w_h, w_prev, cr_bug, w_dir, w_tar, w_tino, cr_dir_tar, cr_tino_none)?;
        let (g1_tm, g2_tm) = {
            let a = cp.arena_mut();
            let ld = mk_recovery_load_val(a, w_h, w_prev, cr_bug, w_dir, w_tar);
            ({ let __hb_320 = mk_some(a, ver_t, w_ov); a.mk_eq_typed(opt_v, ld, __hb_320) }, { let __hb_319 = mk_some(a, ver_t, w_nv); a.mk_eq_typed(opt_v, ld, __hb_319) })
        };
        let br1 = {
            let h1 = cp.assume(g1_tm);
            let eq = { let __hb_318 = cp.sym(h1)?; cp.trans(__hb_318, actual_none)? }; // SOME w_ov = NONE
            let neq = cp_opt_some_neq_none(cp, pc, ver_t, w_ov)?;
            { let __hb_317 = cp.not_elim(l, neq, eq)?; cp.disch(l, g1_tm, __hb_317)? }
        };
        let br2 = {
            let h2 = cp.assume(g2_tm);
            let eq = { let __hb_316 = cp.sym(h2)?; cp.trans(__hb_316, actual_none)? }; // SOME w_nv = NONE
            let neq = cp_opt_some_neq_none(cp, pc, ver_t, w_nv)?;
            { let __hb_315 = cp.not_elim(l, neq, eq)?; cp.disch(l, g2_tm, __hb_315)? }
        };
        let fls = cp.or_elim(l, claimed_disj, br1, br2)?;
        cp.not_intro(l, claim, fls)
    })
}

/// Negative Control 3 (0 hypotheses): `inplace_overwrite_violates_atomic_write`
/// Refutes the universal claim that in-place overwrite (`BUGGY_INPLACE_WRITE d ino new_sec`)
/// satisfies `ATOMIC_WRITE_INV`: constructs a genuine 512B intra-sector tear at `byte_cut = 152`
/// (header of `old_sec` + digest of `new_sec`) under a concrete honest `CrashSchedule` where
/// `d0 != d1`, causing `VERIFY_DISK_BLK` to return `NONE` and `RECOVERY_LOAD_VAL` to return `NONE`!
fn admit_inplace_overwrite_violates_atomic_write(
    core: &mut Core,
    bv: &BvTheoryHashes,
    lc: &ListCombHashes,
    ct: &CoreTypesHashes,
    tr: &TransitionsHashes,
    fr: &FramingHashes,
    pd: &ProtocolDefHashes,
) -> Result<Hash, CombError> {
    let pc = &bv.pc;
    let na = &pc.na;
    let nl = &na.nl;
    let l = &nl.logic;
    admit_factored_thm(core, register_posix_disk_sigs, |cp| {
        let b = cp.arena().ty_bool();
        let nat = ty_nat(cp.arena_mut());
        let u8_t = ty_bv8(cp.arena_mut());
        let u32_t = ty_bv32(cp.arena_mut());
        let u64_t = ty_bv64(cp.arena_mut());
        let d128 = ty_digest128(cp.arena_mut());
        let bs = ty_bytes(cp.arena_mut());
        let s512 = ty_sector512(cp.arena_mut());
        let s4k = ty_sector4k(cp.arena_mut());
        let ls4k = ty_list(cp.arena_mut(), s4k);
        let opt_ino = ty_option(cp.arena_mut(), nat);
        let opt_s4k = ty_option(cp.arena_mut(), s4k);
        let fdt = ty_fd_target(cp.arena_mut());
        let dk = ty_dir_key(cp.arena_mut());
        let p_ns = ty_pair(cp.arena_mut(), nat, s4k);
        let dw = ty_dirty_write(cp.arena_mut());
        let dwl = ty_list(cp.arena_mut(), dw);
        let dd = ty_dirty_dir(cp.arena_mut());
        let ddl = ty_list(cp.arena_mut(), dd);
        let fe = ty_fail_event(cp.arena_mut());
        let disk = ty_posix_disk(cp.arena_mut());
        let sc = ty_crash_sched(cp.arena_mut());
        let h_ty = ty_hash_fn(cp.arena_mut());
        let ver_t = ty_verified_blk(cp.arena_mut());
        let opt_v = ty_option(cp.arena_mut(), ver_t);
        let parsed_t = ty_parsed_blk(cp.arena_mut());
        let opt_p = ty_option(cp.arena_mut(), parsed_t);
        let p3_ty = ty_pair(cp.arena_mut(), bs, d128);
        let p2_ty = ty_pair(cp.arena_mut(), d128, p3_ty);
        let p1_ty = ty_pair(cp.arena_mut(), u64_t, p2_ty);
        let p_sb = ty_pair(cp.arena_mut(), u64_t, bs);

        let nz = mk_nat_zero(cp.arena_mut());
        let nil_b = mk_nil(cp.arena_mut(), u8_t);
        let nil_dw = mk_nil(cp.arena_mut(), dw);
        let nil_dd = mk_nil(cp.arena_mut(), dd);
        let nil_s4k = mk_nil(cp.arena_mut(), s4k);
        let nil_fe = mk_nil(cp.arena_mut(), fe);
        let b0 = mk_bv64_zero(cp.arena_mut());
        let b1 = mk_bv64_one(cp.arena_mut());
        let u8_0 = mk_bv8_zero(cp.arena_mut());
        let u8_1 = mk_bv8_one(cp.arena_mut());
        let n128 = mk_nat_numeral(cp.arena_mut(), 128);
        let n152 = mk_nat_numeral(cp.arena_mut(), 152);
        let n360 = mk_nat_numeral(cp.arena_mut(), 360);
        let n512 = mk_nat_numeral(cp.arena_mut(), 512);

        // Universal claim to refute:
        // ∀ h prev d dir name ino old_sec new_sec old_v new_v.
        //   (clean d ∧ durable_dir d (dir, name) = SOME ino ∧ LIST_NTH (durable_inodes d ino) 0 = SOME old_sec
        //    ∧ VERIFY_DISK_BLK h prev (SECTOR4K_TO_BYTES old_sec) = SOME old_v
        //    ∧ VERIFY_DISK_BLK h prev (SECTOR4K_TO_BYTES new_sec) = SOME new_v)
        //   ==> ATOMIC_WRITE_INV h prev (BUGGY_INPLACE_WRITE d ino new_sec) dir name old_v new_v
        let vh = cp.arena_mut().mk_fvar(0, h_ty);
        let vprev = cp.arena_mut().mk_fvar(1, d128);
        let vd = cp.arena_mut().mk_fvar(2, disk);
        let vdir = cp.arena_mut().mk_fvar(3, nat);
        let vname = cp.arena_mut().mk_fvar(4, bs);
        let vino = cp.arena_mut().mk_fvar(5, nat);
        let vosec = cp.arena_mut().mk_fvar(6, s4k);
        let vnsec = cp.arena_mut().mk_fvar(7, s4k);
        let vov = cp.arena_mut().mk_fvar(8, ver_t);
        let vnv = cp.arena_mut().mk_fvar(9, ver_t);

        let claim_body = {
            let a = cp.arena_mut();
            let k = mk_pair(a, nat, bs, vdir, vname);
            let c1 = { let __hb_314 = mk_disk_dirty_writes(a, vd); a.mk_eq_typed(dwl, __hb_314, nil_dw) };
            let c2 = { let __hb_313 = mk_disk_dirty_dirs(a, vd); a.mk_eq_typed(ddl, __hb_313, nil_dd) };
            let c3 = { let dd0 = mk_disk_durable_dir(a, vd); let lhs = a.mk_app(dd0, k); let rhs = mk_some(a, nat, vino); a.mk_eq_typed(opt_ino, lhs, rhs) };
            let c4 = { let di0 = mk_disk_durable_inodes(a, vd); let lst = a.mk_app(di0, vino); let lhs = mk_list_nth(a, s4k, lst, nz); let rhs = mk_some(a, s4k, vosec); a.mk_eq_typed(opt_s4k, lhs, rhs) };
            let c5 = { let __hb_307 = { let __hb_221 = mk_sector4k_to_bytes(a, vosec); mk_verify_disk_blk(a, vh, vprev, __hb_221) }; let __hb_308 = mk_some(a, ver_t, vov); a.mk_eq_typed(opt_v, __hb_307, __hb_308) };
            let c6 = { let __hb_305 = { let __hb_220 = mk_sector4k_to_bytes(a, vnsec); mk_verify_disk_blk(a, vh, vprev, __hb_220) }; let __hb_306 = mk_some(a, ver_t, vnv); a.mk_eq_typed(opt_v, __hb_305, __hb_306) };
            let buggy = mk_buggy_inplace_write(a, vd, vino, vnsec);
            let g = mk_atomic_write_inv(a, vh, vprev, buggy, vdir, vname, vov, vnv);
            let mut acc = g;
            for p in [c6, c5, c4, c3, c2, c1] {
                acc = mk_c_imp(a, p, acc);
            }
            acc
        };
        let vars = [
            (0, h_ty), (1, d128), (2, disk), (3, nat), (4, bs),
            (5, nat), (6, s4k), (7, s4k), (8, ver_t), (9, ver_t),
        ];
        let claim = {
            let a = cp.arena_mut();
            let mut cur = claim_body;
            for &(vid, ty) in vars.iter().rev() {
                cur = mk_c_forall(a, vid, ty, cur);
            }
            cur
        };
        let h_claim = cp.assume(claim);

        // Concrete digests d0 = DIGEST128_ZERO, d1 = ABS_DIGEST128 (REPLICATE 128 BV8_ONE)
        let w_prev = mk_digest128_zero(cp.arena_mut());
        let d0 = w_prev;
        let rep_128_0 = mk_list_replicate(cp.arena_mut(), u8_t, n128, u8_0);
        let rep_128_1 = mk_list_replicate(cp.arena_mut(), u8_t, n128, u8_1);
        let d1 = mk_abs_digest128(cp.arena_mut(), rep_128_1);
        let pre_old = mk_disk_blk_preimage(cp.arena_mut(), b0, b0, w_prev, nil_b);
        let pre_new = mk_disk_blk_preimage(cp.arena_mut(), b1, b0, w_prev, nil_b);

        // Hash function: h bs = COND (bs = pre_old) d0 d1
        let w_h = {
            let a = cp.arena_mut();
            let zx = a.mk_fvar(50, bs);
            { let __hb_304 = { let __hb_219 = a.mk_eq_typed(bs, zx, pre_old); mk_c_cond(a, d128, __hb_219, d0, d1) }; mk_lam(a, 50, bs, __hb_304) }
        };
        // Prove d0 != d1
        let d0_neq_d1 = {
            let hyp = cp.arena_mut().mk_eq_typed(d128, d0, d1);
            let h = cp.assume(hyp);
            let rep_c = cp.arena_mut().mk_const0(C_REP_DIGEST128);
            let r_eq = cp.app_eq(rep_c, h)?;
            // REP d0 = REPLICATE 128 0
            let d0_def = { let __hb_303 = { let __hb_218 = mk_abs_digest128(cp.arena_mut(), rep_128_0); cp.arena_mut().mk_eq_typed(d128, d0, __hb_218) }; cp.ref_thm(ct.digest128_zero_def, __hb_303) };
            let is_d128_s = {
                let a = cp.arena_mut();
                let zbs = a.mk_fvar(0, bs);
                { let __hb_301 = { let __hb_217 = a.mk_const0(C_IS_DIGEST128_REP); a.mk_app(__hb_217, zbs) }; let __hb_302 = { let __hb_216 = mk_list_len(a, u8_t, zbs); a.mk_eq_typed(nat, __hb_216, n128) }; a.mk_eq_typed(b, __hb_301, __hb_302) }
            };
            let lr_s = {
                let a = cp.arena_mut();
                let tv0 = a.ty_var(0);
                let zn = a.mk_fvar(0, nat);
                let zx = a.mk_fvar(1, tv0);
                { let __hb_300 = { let __hb_215 = mk_list_replicate(a, tv0, zn, zx); mk_list_len(a, tv0, __hb_215) }; a.mk_eq_typed(nat, __hb_300, zn) }
            };
            let ra_s = {
                let a = cp.arena_mut();
                let zbs = a.mk_fvar(0, bs);
                let pred_app = { let __hb_214 = a.mk_const0(C_IS_DIGEST128_REP); a.mk_app(__hb_214, zbs) };
                let eq_bs = { let __hb_213 = { let __hb_49 = mk_abs_digest128(a, zbs); mk_rep_digest128(a, __hb_49) }; a.mk_eq_typed(bs, __hb_213, zbs) };
                a.mk_eq_typed(b, pred_app, eq_bs)
            };
            let rep_d0 = {
                let l0 = cp.use_lemma(lc.list_len_replicate, lr_s, vec![(0, u8_t)], vec![(0, nat, n128), (1, u8_t, u8_0)])?;
                let is0 = { let __hb_297 = cp.use_lemma(ct.is_digest128_rep_unfold, is_d128_s, vec![], vec![(0, bs, rep_128_0)])?; cp.eq_mp_rev(__hb_297, l0)? };
                let ra0 = { let __hb_296 = cp.use_lemma(ct.digest128_bij.rep_abs, ra_s, vec![], vec![(0, bs, rep_128_0)])?; cp.eq_mp(__hb_296, is0)? };
                { let __hb_295 = cp.app_eq(rep_c, d0_def)?; cp.trans(__hb_295, ra0)? }
            };
            let rep_d1 = {
                let l1 = cp.use_lemma(lc.list_len_replicate, lr_s, vec![(0, u8_t)], vec![(0, nat, n128), (1, u8_t, u8_1)])?;
                let is1 = { let __hb_294 = cp.use_lemma(ct.is_digest128_rep_unfold, is_d128_s, vec![], vec![(0, bs, rep_128_1)])?; cp.eq_mp_rev(__hb_294, l1)? };
                { let __hb_293 = cp.use_lemma(ct.digest128_bij.rep_abs, ra_s, vec![], vec![(0, bs, rep_128_1)])?; cp.eq_mp(__hb_293, is1)? }
            };
            let reps_eq = { let __hb_292 = &[cp.sym(rep_d0)?, r_eq, rep_d1]; cp.trans_chain(__hb_292)? };
            // Compare head of REPLICATE 128 0 vs REPLICATE 128 1 using 128 = Suc 127
            let n127 = mk_nat_numeral(cp.arena_mut(), 127);
            let eq_128 = {
                let a = cp_prove_nat_add_numeral(cp, na, 127, 1)?;
                let one_u = cp.prove_numeral_eq_unary(na, 1)?;
                let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
                let c = { let __hb_291 = cp.refl(n127)?; cp.app2_eq(add_c, __hb_291, one_u)? };
                let b = { let __hb_289 = cp.nat_add_suc_r(na, n127, nz); let __hb_290 = { let __hb_211 = cp.arena_mut().mk_const0(C_NAT_SUC); let __hb_212 = cp.nat_add_zero_r(na, n127); cp.app_eq(__hb_211, __hb_212)? }; cp.trans(__hb_289, __hb_290)? };
                { let __hb_288 = &[cp.sym(a)?, c, b]; cp.trans_chain(__hb_288)? }
            };
            let rep_u8_c = cp.arena_mut().mk_const(C_LIST_REPLICATE, vec![u8_t]);
            let rs_s = {
                let a = cp.arena_mut();
                let tv0 = a.ty_var(0);
                let l0 = ty_list(a, tv0);
                let zn = a.mk_fvar(0, nat);
                let zx = a.mk_fvar(1, tv0);
                { let __hb_286 = { let __hb_210 = mk_nat_suc(a, zn); mk_list_replicate(a, tv0, __hb_210, zx) }; let __hb_287 = { let __hb_209 = mk_list_replicate(a, tv0, zn, zx); mk_cons(a, tv0, zx, __hb_209) }; a.mk_eq_typed(l0, __hb_286, __hb_287) }
            };
            let hc_s = {
                let a = cp.arena_mut();
                let tv0 = a.ty_var(0);
                let l0 = ty_list(a, tv0);
                let zd = a.mk_fvar(0, tv0);
                let zh = a.mk_fvar(2, tv0);
                let zt = a.mk_fvar(3, l0);
                { let __hb_285 = { let __hb_208 = mk_cons(a, tv0, zh, zt); mk_list_head_or(a, tv0, zd, __hb_208) }; a.mk_eq_typed(tv0, __hb_285, zh) }
            };
            let hd_c = { let __hb_284 = cp.arena_mut().mk_const(C_LIST_HEAD_OR, vec![u8_t]); cp.arena_mut().mk_app(__hb_284, u8_0) };
            let h_0 = { let __hb_283 = &[
                { let __hb_207 = { let __hb_48 = cp.refl(u8_0)?; cp.app2_eq(rep_u8_c, eq_128, __hb_48)? }; cp.app_eq(hd_c, __hb_207)? },
                { let __hb_206 = cp.use_lemma(lc.list_replicate_suc, rs_s, vec![(0, u8_t)], vec![(0, nat, n127), (1, u8_t, u8_0)])?; cp.app_eq(hd_c, __hb_206)? },
                { let __hb_205 = vec![(0, u8_t, u8_0), (2, u8_t, u8_0), (3, bs, mk_list_replicate(cp.arena_mut(), u8_t, n127, u8_0))]; cp.use_lemma(lc.list_head_or_cons, hc_s, vec![(0, u8_t)], __hb_205)? },
            ]; cp.trans_chain(__hb_283)? };
            let h_1 = { let __hb_282 = &[
                { let __hb_204 = { let __hb_47 = cp.refl(u8_1)?; cp.app2_eq(rep_u8_c, eq_128, __hb_47)? }; cp.app_eq(hd_c, __hb_204)? },
                { let __hb_203 = cp.use_lemma(lc.list_replicate_suc, rs_s, vec![(0, u8_t)], vec![(0, nat, n127), (1, u8_t, u8_1)])?; cp.app_eq(hd_c, __hb_203)? },
                { let __hb_202 = vec![(0, u8_t, u8_0), (2, u8_t, u8_1), (3, bs, mk_list_replicate(cp.arena_mut(), u8_t, n127, u8_1))]; cp.use_lemma(lc.list_head_or_cons, hc_s, vec![(0, u8_t)], __hb_202)? },
            ]; cp.trans_chain(__hb_282)? };
            let u8_eq = { let __hb_281 = &[cp.sym(h_0)?, cp.app_eq(hd_c, reps_eq)?, h_1]; cp.trans_chain(__hb_281)? };
            let u8_neq = cp_prove_bv_zero_neq_one(
                cp, bv, &bv.bv8, crate::bv::TY_BV8, crate::bv::C_BV8_ZERO, C_BV8_ONE,
                crate::bv::C_BV8_OF_NAT, crate::bv::C_REP_BV8, crate::bv::C_BV8_MOD, 8,
            )?;
            { let __hb_280 = cp.not_elim(l, u8_neq, u8_eq)?; cp.not_intro(l, hyp, __hb_280)? }
        };

        // Prove h pre_old = d0 and h pre_new = d1
        let h_pre_old = {
            let s1 = cp.beta(w_h, pre_old)?;
            let (_, _, rhs) = cp.arena().dest_eq(s1.concl)?;
            let (ca, el) = crate::logic::dest_app(cp.arena(), rhs)?;
            let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
            { let __hb_279 = cp_cond_refl(cp, l, d128, pre_old, th, el)?; cp.trans(s1, __hb_279)? }
        };
        let pre_new_neq_old = {
            // If pre_new = pre_old, extract epoch via DROP 18 + TAKE 8 + BYTES_TO_LE8 + LE8_TO_U64 => BV64_ONE = BV64_ZERO!
            let hyp = cp.arena_mut().mk_eq_typed(bs, pre_new, pre_old);
            let h = cp.assume(hyp);
            // Unfold preimages
            let u_pre_s = {
                let a = cp.arena_mut();
                let ze = a.mk_fvar(0, u64_t);
                let zs = a.mk_fvar(1, u64_t);
                let zp = a.mk_fvar(2, d128);
                let zpl = a.mk_fvar(3, bs);
                { let __hb_277 = mk_disk_blk_preimage(a, ze, zs, zp, zpl); let __hb_278 = { let __hb_200 = a.mk_const0(C_TAG_DISK_BLK); let __hb_201 = mk_disk_blk_body(a, ze, zs, zp, zpl); mk_append(a, u8_t, __hb_200, __hb_201) }; a.mk_eq_typed(bs, __hb_277, __hb_278) }
            };
            let u_body_s = {
                let a = cp.arena_mut();
                let ze = a.mk_fvar(0, u64_t);
                let zs = a.mk_fvar(1, u64_t);
                let zp = a.mk_fvar(2, d128);
                let zpl = a.mk_fvar(3, bs);
                let ep_bs = { let __hb_276 = mk_u64_to_le8(a, ze); mk_le8_to_bytes(a, __hb_276) };
                let sq_bs = { let __hb_275 = mk_u64_to_le8(a, zs); mk_le8_to_bytes(a, __hb_275) };
                let pv_bs = mk_rep_digest128(a, zp);
                let pl_bs = { let __hb_274 = { let __hb_199 = { let __hb_46 = mk_list_len(a, u8_t, zpl); mk_bv32_of_nat(a, __hb_46) }; mk_u32_to_le4(a, __hb_199) }; mk_le4_to_bytes(a, __hb_274) };
                { let __hb_272 = mk_disk_blk_body(a, ze, zs, zp, zpl); let __hb_273 = { let __hb_198 = { let __hb_45 = { let __hb_11 = mk_append(a, u8_t, pl_bs, zpl); mk_append(a, u8_t, pv_bs, __hb_11) }; mk_append(a, u8_t, sq_bs, __hb_45) }; mk_append(a, u8_t, ep_bs, __hb_198) }; a.mk_eq_typed(bs, __hb_272, __hb_273) }
            };
            let tag_tm = cp.arena_mut().mk_const0(C_TAG_DISK_BLK);
            let tag_len = mk_list_len(cp.arena_mut(), u8_t, tag_tm);
            let drop_c = { let __hb_271 = cp.arena_mut().mk_const(C_LIST_DROP, vec![u8_t]); cp.arena_mut().mk_app(__hb_271, tag_len) };
            let dr_s = {
                let a = cp.arena_mut();
                let tv0 = a.ty_var(0);
                let l0 = ty_list(a, tv0);
                let zx = a.mk_fvar(0, l0);
                let zy = a.mk_fvar(1, l0);
                { let __hb_270 = { let __hb_196 = mk_list_len(a, tv0, zx); let __hb_197 = mk_append(a, tv0, zx, zy); mk_list_drop(a, tv0, __hb_196, __hb_197) }; a.mk_eq_typed(l0, __hb_270, zy) }
            };
            let tk_s = {
                let a = cp.arena_mut();
                let tv0 = a.ty_var(0);
                let l0 = ty_list(a, tv0);
                let zx = a.mk_fvar(0, l0);
                let zy = a.mk_fvar(1, l0);
                { let __hb_269 = { let __hb_194 = mk_list_len(a, tv0, zx); let __hb_195 = mk_append(a, tv0, zx, zy); mk_list_take(a, tv0, __hb_194, __hb_195) }; a.mk_eq_typed(l0, __hb_269, zx) }
            };
            let b_old = mk_disk_blk_body(cp.arena_mut(), b0, b0, w_prev, nil_b);
            let b_new = mk_disk_blk_body(cp.arena_mut(), b1, b0, w_prev, nil_b);
            let u_po = cp.use_lemma(fr.disk_blk_preimage_unfold, u_pre_s, vec![], vec![(0, u64_t, b0), (1, u64_t, b0), (2, d128, w_prev), (3, bs, nil_b)])?;
            let u_pn = cp.use_lemma(fr.disk_blk_preimage_unfold, u_pre_s, vec![], vec![(0, u64_t, b1), (1, u64_t, b0), (2, d128, w_prev), (3, bs, nil_b)])?;
            let dr_n = { let __hb_267 = cp.app_eq(drop_c, u_pn)?; let __hb_268 = cp.use_lemma(lc.list_drop_append_len, dr_s, vec![(0, u8_t)], vec![(0, bs, tag_tm), (1, bs, b_new)])?; cp.trans(__hb_267, __hb_268)? };
            let dr_o = { let __hb_265 = cp.app_eq(drop_c, u_po)?; let __hb_266 = cp.use_lemma(lc.list_drop_append_len, dr_s, vec![(0, u8_t)], vec![(0, bs, tag_tm), (1, bs, b_old)])?; cp.trans(__hb_265, __hb_266)? };
            let body_eq = { let __hb_264 = &[cp.sym(dr_n)?, cp.app_eq(drop_c, h)?, dr_o]; cp.trans_chain(__hb_264)? };

            let n8 = mk_nat_numeral(cp.arena_mut(), 8);
            let take8_c = { let __hb_263 = cp.arena_mut().mk_const(C_LIST_TAKE, vec![u8_t]); cp.arena_mut().mk_app(__hb_263, n8) };
            let b8 = ty_byte8(cp.arena_mut());
            let l8_s = {
                let a = cp.arena_mut();
                let zt = a.mk_fvar(0, b8);
                { let __hb_262 = { let __hb_193 = mk_le8_to_bytes(a, zt); mk_list_len(a, u8_t, __hb_193) }; a.mk_eq_typed(nat, __hb_262, n8) }
            };
            let ep_n_bs = {
                let a = cp.arena_mut();
                { let __hb_261 = mk_u64_to_le8(a, b1); mk_le8_to_bytes(a, __hb_261) }
            };
            let ep_o_bs = {
                let a = cp.arena_mut();
                { let __hb_260 = mk_u64_to_le8(a, b0); mk_le8_to_bytes(a, __hb_260) }
            };
            let rest_body = {
                let a = cp.arena_mut();
                let sq_bs = { let __hb_259 = mk_u64_to_le8(a, b0); mk_le8_to_bytes(a, __hb_259) };
                let pv_bs = mk_rep_digest128(a, w_prev);
                let pl_bs = { let __hb_258 = { let __hb_192 = { let __hb_44 = mk_list_len(a, u8_t, nil_b); mk_bv32_of_nat(a, __hb_44) }; mk_u32_to_le4(a, __hb_192) }; mk_le4_to_bytes(a, __hb_258) };
                { let __hb_257 = { let __hb_191 = mk_append(a, u8_t, pl_bs, nil_b); mk_append(a, u8_t, pv_bs, __hb_191) }; mk_append(a, u8_t, sq_bs, __hb_257) }
            };
            let tk_c = cp.arena_mut().mk_const(C_LIST_TAKE, vec![u8_t]);
            let len_ep_n = { let __hb_256 = vec![(0, b8, mk_u64_to_le8(cp.arena_mut(), b1))]; cp.use_lemma(fr.le8_bytes_len, l8_s, vec![], __hb_256)? };
            let len_ep_o = { let __hb_255 = vec![(0, b8, mk_u64_to_le8(cp.arena_mut(), b0))]; cp.use_lemma(fr.le8_bytes_len, l8_s, vec![], __hb_255)? };
            let u_bn = cp.use_lemma(fr.disk_blk_body_unfold, u_body_s, vec![], vec![(0, u64_t, b1), (1, u64_t, b0), (2, d128, w_prev), (3, bs, nil_b)])?;
            let u_bo = cp.use_lemma(fr.disk_blk_body_unfold, u_body_s, vec![], vec![(0, u64_t, b0), (1, u64_t, b0), (2, d128, w_prev), (3, bs, nil_b)])?;
            let tk_n = { let __hb_253 = { let __hb_190 = cp.sym(len_ep_n)?; cp.app2_eq(tk_c, __hb_190, u_bn)? }; let __hb_254 = cp.use_lemma(lc.list_take_append_len, tk_s, vec![(0, u8_t)], vec![(0, bs, ep_n_bs), (1, bs, rest_body)])?; cp.trans(__hb_253,__hb_254,
            )? };
            let tk_o = { let __hb_251 = { let __hb_189 = cp.sym(len_ep_o)?; cp.app2_eq(tk_c, __hb_189, u_bo)? }; let __hb_252 = cp.use_lemma(lc.list_take_append_len, tk_s, vec![(0, u8_t)], vec![(0, bs, ep_o_bs), (1, bs, rest_body)])?; cp.trans(__hb_251,__hb_252,
            )? };
            let ep_bs_eq = { let __hb_250 = &[cp.sym(tk_n)?, cp.app_eq(take8_c, body_eq)?, tk_o]; cp.trans_chain(__hb_250)? };
            let b2l8_c = cp.arena_mut().mk_const0(C_BYTES_TO_LE8);
            let l8u_c = cp.arena_mut().mk_const0(crate::bv::C_LE8_TO_U64);
            let rt8_s = {
                let a = cp.arena_mut();
                let zt = a.mk_fvar(0, b8);
                { let __hb_249 = { let __hb_188 = mk_le8_to_bytes(a, zt); mk_bytes_to_le8(a, __hb_188) }; a.mk_eq_typed(b8, __hb_249, zt) }
            };
            let u8_s = {
                let a = cp.arena_mut();
                let zx = a.mk_fvar(0, u64_t);
                { let __hb_248 = { let __hb_187 = mk_u64_to_le8(a, zx); mk_le8_to_u64(a, __hb_187) }; a.mk_eq_typed(u64_t, __hb_248, zx) }
            };
            let dec_n = { let __hb_246 = { let __hb_186 = { let __hb_43 = vec![(0, b8, mk_u64_to_le8(cp.arena_mut(), b1))]; cp.use_lemma(fr.le8_bytes_roundtrip, rt8_s, vec![], __hb_43)? }; cp.app_eq(l8u_c, __hb_186)? }; let __hb_247 = cp.use_lemma(bv.le8_to_u64_u64_to_le8, u8_s, vec![], vec![(0, u64_t, b1)])?; cp.trans(__hb_246,__hb_247,
            )? };
            let dec_o = { let __hb_244 = { let __hb_185 = { let __hb_42 = vec![(0, b8, mk_u64_to_le8(cp.arena_mut(), b0))]; cp.use_lemma(fr.le8_bytes_roundtrip, rt8_s, vec![], __hb_42)? }; cp.app_eq(l8u_c, __hb_185)? }; let __hb_245 = cp.use_lemma(bv.le8_to_u64_u64_to_le8, u8_s, vec![], vec![(0, u64_t, b0)])?; cp.trans(__hb_244,__hb_245,
            )? };
            let b1_eq_b0 = { let __hb_243 = &[cp.sym(dec_n)?, { let __hb_184 = cp.app_eq(b2l8_c, ep_bs_eq)?; cp.app_eq(l8u_c, __hb_184)? }, dec_o]; cp.trans_chain(__hb_243)? };
            let b0_neq_b1 = cp_prove_bv_zero_neq_one(
                cp, bv, &bv.bv64, crate::bv::TY_BV64, C_BV64_ZERO, C_BV64_ONE,
                crate::bv::C_BV64_OF_NAT, crate::bv::C_REP_BV64, crate::bv::C_BV64_MOD, 64,
            )?;
            { let __hb_242 = { let __hb_183 = cp.sym(b1_eq_b0)?; cp.not_elim(l, b0_neq_b1, __hb_183)? }; cp.not_intro(l, hyp, __hb_242)? }
        };
        let h_pre_new = {
            let s1 = cp.beta(w_h, pre_new)?;
            let (_, _, rhs) = cp.arena().dest_eq(s1.concl)?;
            let (ca, el) = crate::logic::dest_app(cp.arena(), rhs)?;
            let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
            { let __hb_241 = cp_cond_of_false(cp, l, d128, pre_new_neq_old, th, el)?; cp.trans(s1, __hb_241)? }
        };

        // Concrete disk witness
        let w_dir = nz;
        let w_name = nil_b;
        let w_ino = nz;
        let w_ov = {
            let a = cp.arena_mut();
            { let __hb_240 = mk_pair(a, u64_t, bs, b0, nil_b); mk_pair(a, u64_t, p_sb, b0, __hb_240) }
        };
        let w_nv = {
            let a = cp.arena_mut();
            { let __hb_239 = mk_pair(a, u64_t, bs, b0, nil_b); mk_pair(a, u64_t, p_sb, b1, __hb_239) }
        };
        let enc_old = mk_encode_disk_blk(cp.arena_mut(), w_h, b0, b0, w_prev, nil_b);
        let enc_new = mk_encode_disk_blk(cp.arena_mut(), w_h, b1, b0, w_prev, nil_b);
        let w_osec = mk_bytes_to_sector4k(cp.arena_mut(), enc_old);
        let w_nsec = mk_bytes_to_sector4k(cp.arena_mut(), enc_new);
        let w_k = mk_pair(cp.arena_mut(), nat, bs, w_dir, w_name);
        let w_inodes = { let __hb_238 = mk_cons(cp.arena_mut(), s4k, w_osec, nil_s4k); mk_lam(cp.arena_mut(), 51, nat, __hb_238) };
        let w_ddir = { let __hb_237 = mk_some(cp.arena_mut(), nat, w_ino); mk_lam(cp.arena_mut(), 52, dk, __hb_237) };
        let w_open_fds = { let __hb_236 = mk_none(cp.arena_mut(), fdt); cp.arena_mut().mk_abs(u32_t, __hb_236) };
        let d_vals = [w_inodes, w_inodes, nil_dw, w_ddir, w_ddir, nil_dd, w_open_fds, nil_fe];
        let w_d = mk_posix_disk(cp.arena_mut(), d_vals[0], d_vals[1], d_vals[2], d_vals[3], d_vals[4], d_vals[5], d_vals[6], d_vals[7]);
        let ftys = disk_field_tys(cp.arena_mut());

        // Instantiate claim & discharge 6 preconditions
        let mut inst = h_claim;
        for t in [w_h, w_prev, w_d, w_dir, w_name, w_ino, w_osec, w_nsec, w_ov, w_nv] {
            inst = cp.forall_elim(l, inst, t)?;
        }
        let p1 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 2, C_MK_POSIX_DISK, C_DISK_DIRTY_WRITES, &ftys, &d_vals)?;
        let p2 = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 5, C_MK_POSIX_DISK, C_DISK_DIRTY_DIRS, &ftys, &d_vals)?;
        let p3 = {
            let pr = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 4, C_MK_POSIX_DISK, C_DISK_DURABLE_DIR, &ftys, &d_vals)?;
            { let __hb_181 = { let __hb_235 = cp.refl(w_k)?; cp.mk_comb(pr, __hb_235)? }; let __hb_182 = cp.beta(w_ddir, w_k)?; cp.trans(__hb_181, __hb_182)? }
        };
        let p4 = {
            let pr = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 1, C_MK_POSIX_DISK, C_DISK_DURABLE_INODES, &ftys, &d_vals)?;
            let lst_eq = { let __hb_179 = { let __hb_234 = cp.refl(w_ino)?; cp.mk_comb(pr, __hb_234)? }; let __hb_180 = cp.beta(w_inodes, w_ino)?; cp.trans(__hb_179, __hb_180)? };
            let nth_c = cp.arena_mut().mk_const(crate::godel_switch::C_LIST_NTH, vec![s4k]);
            { let __hb_177 = { let __hb_233 = cp.refl(nz)?; cp.app2_eq(nth_c, lst_eq, __hb_233)? }; let __hb_178 = cp_list_nth_cons_zero(cp, na, s4k, w_osec, nil_s4k)?; cp.trans(__hb_177, __hb_178)? }
        };
        let p5 = cp_verify_encoded_empty_sector4k(cp, bv, lc, ct, fr, w_h, b0, b0, w_prev)?;
        let p6 = cp_verify_encoded_empty_sector4k(cp, bv, lc, ct, fr, w_h, b1, b0, w_prev)?;

        let mut inv_th = inst;
        for p in [p1, p2, p3, p4, p5, p6] {
            inv_th = cp.mp(l, inv_th, p)?;
        }

        // Construct tearing honest CrashSchedule:
        // sched_writes = [(w_ino, 0, w_nsec)], sub_mask = FALSE, tear_idx = 0, byte_cut = 152, dirs = [], lying = NONE
        let entry = { let __hb_232 = mk_pair(cp.arena_mut(), nat, s4k, nz, w_nsec); mk_pair(cp.arena_mut(), nat, p_ns, w_ino, __hb_232) };
        let single_dw = mk_cons(cp.arena_mut(), dw, entry, nil_dw);
        let mask_f = { let __hb_231 = mk_c_false(cp.arena_mut()); mk_lam_many(cp.arena_mut(), &[(50, nat), (51, nat), (52, nat)], __hb_231) };
        let idx_0 = mk_lam_many(cp.arena_mut(), &[(50, nat), (51, nat)], nz);
        let cut_152 = mk_lam_many(cp.arena_mut(), &[(50, nat), (51, nat)], n152);
        let lying_none = { let __hb_230 = mk_none(cp.arena_mut(), s4k); mk_lam_many(cp.arena_mut(), &[(50, nat), (51, nat)], __hb_230) };
        let sc_vals = [single_dw, mask_f, idx_0, cut_152, nil_dd, lying_none];
        let sc_ftys = [
            dwl,
            ty_fun_many(cp.arena_mut(), &[nat, nat, nat], b),
            ty_fun_many(cp.arena_mut(), &[nat, nat], nat),
            ty_fun_many(cp.arena_mut(), &[nat, nat], nat),
            ddl,
            ty_fun_many(cp.arena_mut(), &[nat, nat], opt_s4k),
        ];
        let sched_tear = mk_crash_sched(cp.arena_mut(), sc_vals[0], sc_vals[1], sc_vals[2], sc_vals[3], sc_vals[4], sc_vals[5]);
        let hon_tear = {
            let p_ly = cp_rec_proj_mk(cp, &ct.crash_sched_rec, 5, C_MK_CRASH_SCHED, C_SCHED_LYING_CORRUPT, &sc_ftys, &sc_vals)?;
            let vi = cp.arena_mut().mk_fvar(61, nat);
            let vk = cp.arena_mut().mk_fvar(62, nat);
            let eq_none = { let __hb_40 = { let __hb_175 = { let __hb_229 = cp.refl(vi)?; cp.mk_comb(p_ly, __hb_229)? }; let __hb_176 = cp.refl(vk)?; cp.mk_comb(__hb_175, __hb_176)? }; let __hb_41 = cp.beta_reduce_n(lying_none, &[vi, vk])?; cp.trans(__hb_40, __hb_41)? };
            let all_ik = cp.forall_intro_many(l, &[(61, nat), (62, nat)], eq_none)?;
            let hd_s = {
                let a = cp.arena_mut();
                let zs = a.mk_fvar(0, sc);
                let zi = a.mk_fvar(1, nat);
                let zk = a.mk_fvar(2, nat);
                { let __hb_227 = mk_honest_drive(a, zs); let __hb_228 = { let __hb_174 = { let __hb_39 = { let lc0 = mk_sched_lying_corrupt(a, zs); let __hb_9 = mk_app2(a, lc0, zi, zk); let __hb_10 = mk_none(a, s4k); a.mk_eq_typed(opt_s4k, __hb_9, __hb_10) }; mk_c_forall(a, 2, nat, __hb_39) }; mk_c_forall(a, 1, nat, __hb_174) }; a.mk_eq_typed(b, __hb_227, __hb_228) }
            };
            { let __hb_226 = cp.use_lemma(ct.honest_drive_unfold, hd_s, vec![], vec![(0, sc, sched_tear)])?; cp.eq_mp_rev(__hb_226, all_ik)? }
        };

        let buggy = mk_buggy_inplace_write(cp.arena_mut(), w_d, w_ino, w_nsec);
        let aw_s = {
            let a = cp.arena_mut();
            let zh = a.mk_fvar(0, h_ty);
            let zp = a.mk_fvar(1, d128);
            let zd = a.mk_fvar(2, disk);
            let zdr = a.mk_fvar(3, nat);
            let zn = a.mk_fvar(4, bs);
            let zov = a.mk_fvar(5, ver_t);
            let znv = a.mk_fvar(6, ver_t);
            let zsc = a.mk_fvar(7, sc);
            let cr = mk_crash_step(a, zd, zsc);
            let ld = mk_recovery_load_val(a, zh, zp, cr, zdr, zn);
            let dj = { let __hb_224 = { let __hb_173 = mk_some(a, ver_t, zov); a.mk_eq_typed(opt_v, ld, __hb_173) }; let __hb_225 = { let __hb_172 = mk_some(a, ver_t, znv); a.mk_eq_typed(opt_v, ld, __hb_172) }; mk_c_or(a, __hb_224, __hb_225) };
            { let __hb_222 = mk_atomic_write_inv(a, zh, zp, zd, zdr, zn, zov, znv); let __hb_223 = { let __hb_171 = { let __hb_38 = mk_honest_drive(a, zsc); mk_c_imp(a, __hb_38, dj) }; mk_c_forall(a, 7, sc, __hb_171) }; a.mk_eq_typed(b, __hb_222, __hb_223) }
        };
        let u_aw = cp.use_lemma(
            pd.atomic_write_inv_unfold,
            aw_s,
            vec![],
            vec![(0, h_ty, w_h), (1, d128, w_prev), (2, disk, buggy), (3, nat, w_dir), (4, bs, w_name), (5, ver_t, w_ov), (6, ver_t, w_nv)],
        )?;
        let claimed_disj = { let __hb_221 = { let __hb_170 = cp.eq_mp(u_aw, inv_th)?; cp.forall_elim(l, __hb_170, sched_tear)? }; cp.mp(l, __hb_221, hon_tear)? };

        // Compute CRASH_STEP buggy sched_tear:
        // - durable_dir = SOME w_ino
        // - durable_inodes w_ino sector 0 = SOME torn_sec
        //   where torn_sec = TEAR_SECTOR4K w_osec w_nsec (λk. FALSE) 0 152
        let cr_bug = mk_crash_step(cp.arena_mut(), buggy, sched_tear);
        let u_bug = {
            let s = {
                let a = cp.arena_mut();
                let zd = a.mk_fvar(0, disk);
                let zi = a.mk_fvar(1, nat);
                let zs = a.mk_fvar(2, s4k);
                { let __hb_219 = mk_buggy_inplace_write(a, zd, zi, zs); let __hb_220 = mk_disk_write_sector(a, zd, zi, nz, zs); a.mk_eq_typed(disk, __hb_219, __hb_220) }
            };
            cp.use_lemma(pd.buggy_inplace_write_unfold, s, vec![], vec![(0, disk, w_d), (1, nat, w_ino), (2, s4k, w_nsec)])?
        };
        let ddir_c = cp.arena_mut().mk_const0(C_DISK_DURABLE_DIR);
        let di_c = cp.arena_mut().mk_const0(C_DISK_DURABLE_INODES);
        let dw_c = cp.arena_mut().mk_const0(C_DISK_DIRTY_WRITES);
        let dd_c = cp.arena_mut().mk_const0(C_DISK_DIRTY_DIRS);

        let bug_dd = { let __hb_218 = &[cp.app_eq(dd_c, u_bug)?, cp_disk_write_proj(cp, ct, tr, w_d, w_ino, nz, w_nsec, 5, C_DISK_DIRTY_DIRS)?, p2]; cp.trans_chain(__hb_218)? };
        let bug_ddir = { let __hb_216 = cp.app_eq(ddir_c, u_bug)?; let __hb_217 = cp_disk_write_proj(cp, ct, tr, w_d, w_ino, nz, w_nsec, 4, C_DISK_DURABLE_DIR)?; cp.trans(__hb_216, __hb_217)? };
        let bug_di = { let __hb_214 = cp.app_eq(di_c, u_bug)?; let __hb_215 = cp_disk_write_proj(cp, ct, tr, w_d, w_ino, nz, w_nsec, 1, C_DISK_DURABLE_INODES)?; cp.trans(__hb_214, __hb_215)? };
        let bug_dw = { let __hb_213 = &[
            cp.app_eq(dw_c, u_bug)?,
            cp_disk_write_proj(cp, ct, tr, w_d, w_ino, nz, w_nsec, 2, C_DISK_DIRTY_WRITES)?,
            { let __hb_168 = cp.arena_mut().mk_const(C_APPEND, vec![dw]); let __hb_169 = cp.refl(single_dw)?; cp.app2_eq(__hb_168, p1, __hb_169)? },
            cp_append_nil(cp, nl, dw, single_dw)?,
        ]; cp.trans_chain(__hb_213)? };

        let cr_dir_eq = {
            let cln_d = cp_clean_dir_of_nil_dd(cp, bv, lc, buggy, w_k, bug_dd)?;
            { let s1 = cp_crash_preserves_clean_dir(cp, bv, tr, buggy, sched_tear, w_k, cln_d)?; let rk = cp.refl(w_k)?; let s2 = cp.mk_comb(bug_ddir, rk)?; cp.trans_chain(&[s1, s2, p3])? }
        };

        let mask0 = { let __hb_211 = mk_c_false(cp.arena_mut()); mk_lam(cp.arena_mut(), 52, nat, __hb_211) };
        let torn_sec = mk_tear_sector4k(cp.arena_mut(), w_osec, w_nsec, mask0, nz, n152);
        let cr_sec_eq = {
            let build_cs_vals = |a: &mut HolArena, zd: TermId, zs: TermId| -> [TermId; 8] {
                let vw = a.mk_fvar(3, dw);
                let ve = a.mk_fvar(4, dd);
                let idw = { let __hb_210 = { let __hb_166 = mk_disk_dirty_writes(a, zd); mk_list_mem(a, dw, vw, __hb_166) }; mk_lam(a, 3, dw, __hb_210) };
                let fw = { let __hb_209 = mk_sched_writes(a, zs); mk_list_filter(a, dw, idw, __hb_209) };
                let di1 = { let __hb_208 = mk_disk_durable_inodes(a, zd); mk_apply_crash_writes(a, zs, __hb_208, fw) };
                let di2 = mk_apply_lying_corrupt(a, zs, di1);
                let idd = { let __hb_207 = { let __hb_165 = mk_disk_dirty_dirs(a, zd); mk_list_mem(a, dd, ve, __hb_165) }; mk_lam(a, 4, dd, __hb_207) };
                let dds = { let __hb_206 = mk_sched_dirs(a, zs); mk_list_filter(a, dd, idd, __hb_206) };
                let dd1 = { let __hb_205 = mk_disk_durable_dir(a, zd); mk_apply_dir_list(a, __hb_205, dds) };
                let efds = { let __hb_204 = mk_none(a, fdt); a.mk_abs(u32_t, __hb_204) };
                [di2, di2, nil_dw, dd1, dd1, nil_dd, efds, mk_disk_fault_log(a, zd)]
            };
            let cs_s = {
                let a = cp.arena_mut();
                let zd = a.mk_fvar(0, disk);
                let zs = a.mk_fvar(1, sc);
                let vs = build_cs_vals(a, zd, zs);
                { let __hb_202 = mk_crash_step(a, zd, zs); let __hb_203 = mk_posix_disk(a, vs[0], vs[1], vs[2], vs[3], vs[4], vs[5], vs[6], vs[7]); a.mk_eq_typed(disk, __hb_202, __hb_203) }
            };
            let u = cp.use_lemma(tr.crash_step_unfold, cs_s, vec![], vec![(0, disk, buggy), (1, sc, sched_tear)])?;
            let vals = build_cs_vals(cp.arena_mut(), buggy, sched_tear);
            let idw = {
                let a = cp.arena_mut();
                let vw = a.mk_fvar(3, dw);
                { let __hb_201 = { let __hb_164 = mk_disk_dirty_writes(a, buggy); mk_list_mem(a, dw, vw, __hb_164) }; mk_lam(a, 3, dw, __hb_201) }
            };
            let sw_eq = cp_rec_proj_mk(cp, &ct.crash_sched_rec, 0, C_MK_CRASH_SCHED, C_SCHED_WRITES, &sc_ftys, &sc_vals)?;
            let flt_dw_c = cp.arena_mut().mk_const(C_LIST_FILTER, vec![dw]);
            let fw_eq = {
                let s1 = { let __hb_200 = cp.refl(idw)?; cp.app2_eq(flt_dw_c, __hb_200, sw_eq)? };
                let s2 = cp_filter_cons(cp, lc, dw, idw, entry, nil_dw)?;
                let b_e = cp.beta(idw, entry)?;
                let mem_here = {
                    let mh_s = {
                        let a = cp.arena_mut();
                        let tv0 = a.ty_var(0);
                        let l0 = ty_list(a, tv0);
                        let zx = a.mk_fvar(0, tv0);
                        let zt = a.mk_fvar(3, l0);
                        { let __hb_199 = mk_cons(a, tv0, zx, zt); mk_list_mem(a, tv0, zx, __hb_199) }
                    };
                    let mh = cp.use_lemma(lc.list_mem_here, mh_s, vec![(0, dw)], vec![(0, dw, entry), (3, dwl, nil_dw)])?;
                    let mc = { let __hb_198 = cp.arena_mut().mk_const(C_LIST_MEM, vec![dw]); cp.arena_mut().mk_app(__hb_198, entry) };
                    { let __hb_197 = cp.app_eq(mc, bug_dw)?; cp.eq_mp_rev(__hb_197, mh)? }
                };
                let t_e = cp.eq_mp_rev(b_e, mem_here)?;
                let (_, _, s2_rhs) = cp.arena().dest_eq(s2.concl)?;
                let (ca, el) = crate::logic::dest_app(cp.arena(), s2_rhs)?;
                let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
                let s3 = cp_cond_of_true(cp, l, dwl, t_e, th, el)?;
                let fnil = cp_filter_nil(cp, lc, dw, idw)?;
                let cons_e = { let __hb_196 = cp.arena_mut().mk_const(C_CONS, vec![dw]); cp.arena_mut().mk_app(__hb_196, entry) };
                { let __hb_195 = &[s1, s2, s3, cp.app_eq(cons_e, fnil)?]; cp.trans_chain(__hb_195)? }
            };
            let alch_s = {
                let a = cp.arena_mut();
                let zs = a.mk_fvar(0, sc);
                let zm = { let __hb_194 = ty_inode_map(a); a.mk_fvar(1, __hb_194) };
                { let im = ty_inode_map(a); let h0 = mk_honest_drive(a, zs); let lhs = mk_apply_lying_corrupt(a, zs, zm); let eq = a.mk_eq_typed(im, lhs, zm); mk_c_imp(a, h0, eq) }
            };
            let di1_tm = {
                let a = cp.arena_mut();
                let fw = { let __hb_191 = mk_sched_writes(a, sched_tear); mk_list_filter(a, dw, idw, __hb_191) };
                { let __hb_190 = mk_disk_durable_inodes(a, buggy); mk_apply_crash_writes(a, sched_tear, __hb_190, fw) }
            };
            let rem_lc = { let __hb_189 = { let __hb_162 = vec![(0, sc, sched_tear), (1, ty_inode_map(cp.arena_mut()), di1_tm)]; cp.use_lemma(tr.apply_lying_corrupt_honest, alch_s, vec![], __hb_162)? }; cp.mp(
                l,__hb_189,
                hon_tear,
            )? };
            let acw_c = cp.arena_mut().mk_const0(C_APPLY_CRASH_WRITES);
            let di_bug = mk_disk_durable_inodes(cp.arena_mut(), buggy);
            let acc_s = {
                let a = cp.arena_mut();
                let zs = a.mk_fvar(0, sc);
                let zm = { let __hb_188 = ty_inode_map(a); a.mk_fvar(1, __hb_188) };
                let zh = a.mk_fvar(3, dw);
                let zt = a.mk_fvar(4, dwl);
                { let im = ty_inode_map(a); let c_ht = mk_cons(a, dw, zh, zt); let lhs = mk_apply_crash_writes(a, zs, zm, c_ht); let imt = mk_inode_map_tear(a, zs, zm, zh); let rhs = mk_apply_crash_writes(a, zs, imt, zt); a.mk_eq_typed(im, lhs, rhs) }
            };
            let acn_s = {
                let a = cp.arena_mut();
                let zs = a.mk_fvar(0, sc);
                let zm = { let __hb_186 = ty_inode_map(a); a.mk_fvar(1, __hb_186) };
                { let im = ty_inode_map(a); let lhs = mk_apply_crash_writes(a, zs, zm, nil_dw); a.mk_eq_typed(im, lhs, zm) }
            };
            let imt_tm = mk_inode_map_tear(cp.arena_mut(), sched_tear, di_bug, entry);
            let di_cr_eq = { let __hb_184 = &[
                cp.app_eq(di_c, u)?,
                cp_rec_proj_mk(cp, &ct.posix_disk_rec, 1, C_MK_POSIX_DISK, C_DISK_DURABLE_INODES, &ftys, &vals)?,
                rem_lc,
                { let __hb_158 = &[cp.refl(sched_tear)?, cp.refl(di_bug)?, fw_eq]; cp.app_many_eq(acw_c, __hb_158)? },
                { let __hb_157 = vec![(0, sc, sched_tear), (1, ty_inode_map(cp.arena_mut()), di_bug), (3, dw, entry), (4, dwl, nil_dw)]; cp.use_lemma(tr.apply_crash_writes_cons, acc_s, vec![], __hb_157)? },
                { let __hb_156 = vec![(0, sc, sched_tear), (1, ty_inode_map(cp.arena_mut()), imt_tm)]; cp.use_lemma(tr.apply_crash_writes_nil, acn_s, vec![], __hb_156)? },
            ]; cp.trans_chain(__hb_184)? };
            // Unfold INODE_MAP_TEAR sched_tear di_bug entry w_ino
            let imt_s = {
                let a = cp.arena_mut();
                let zs = a.mk_fvar(0, sc);
                let zm = { let __hb_183 = ty_inode_map(a); a.mk_fvar(1, __hb_183) };
                let zw = a.mk_fvar(2, dw);
                let zj = a.mk_fvar(3, nat);
                let w_ino0 = mk_fst(a, nat, p_ns, zw);
                let w_r0 = mk_snd(a, nat, p_ns, zw);
                let w_idx0 = mk_fst(a, nat, s4k, w_r0);
                let w_val0 = mk_snd(a, nat, s4k, w_r0);
                let z0 = mk_sector4k_zero(a);
                let m_j = a.mk_app(zm, zj);
                let old_s = mk_list_nth_or(a, s4k, z0, w_idx0, m_j);
                let mask = { let __hb_182 = mk_sched_sub_mask(a, zs); mk_app2(a, __hb_182, w_ino0, w_idx0) };
                let tidx = { let __hb_181 = mk_sched_tear_idx(a, zs); mk_app2(a, __hb_181, w_ino0, w_idx0) };
                let bcut = { let __hb_180 = mk_sched_byte_cut(a, zs); mk_app2(a, __hb_180, w_ino0, w_idx0) };
                let torn = mk_tear_sector4k(a, old_s, w_val0, mask, tidx, bcut);
                let upd = mk_list_set_at(a, s4k, z0, w_idx0, torn, m_j);
                let rhs = { let __hb_179 = { let __hb_155 = a.mk_eq_typed(nat, zj, w_ino0); mk_c_cond(a, ls4k, __hb_155, upd, m_j) }; mk_lam(a, 3, nat, __hb_179) };
                { let im = ty_inode_map(a); let lhs = mk_inode_map_tear(a, zs, zm, zw); a.mk_eq_typed(im, lhs, rhs) }
            };
            let u_imt = { let __hb_177 = vec![(0, sc, sched_tear), (1, ty_inode_map(cp.arena_mut()), di_bug), (2, dw, entry)]; cp.use_lemma(tr.inode_map_tear_unfold, imt_s, vec![], __hb_177)? };
            let s1 = { let __hb_175 = cp.trans(di_cr_eq, u_imt)?; let __hb_176 = cp.refl(w_ino)?; cp.mk_comb(__hb_175, __hb_176)? };
            let (_, _, s1_rhs) = cp.arena().dest_eq(s1.concl)?;
            let (lam_tm, _) = crate::logic::dest_app(cp.arena(), s1_rhs)?;
            let s2 = cp.beta(lam_tm, w_ino)?;
            let (_, _, s2_rhs) = cp.arena().dest_eq(s2.concl)?;
            let (ca, el) = crate::logic::dest_app(cp.arena(), s2_rhs)?;
            let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
            let p_sv = mk_pair(cp.arena_mut(), nat, s4k, nz, w_nsec);
            let f_ino = cp.fst_pair(l, nat, p_ns, w_ino, p_sv)?;
            let s3 = { let __hb_174 = cp.sym(f_ino)?; cp_cond_of_true(cp, l, ls4k, __hb_174, th, el)? };
            // Reduce w_idx = 0, w_val = w_nsec, old_s = w_osec, mask = mask0, tidx = 0, bcut = 152
            let r_rest = cp.snd_pair(l, nat, p_ns, w_ino, p_sv)?;
            let fst_ns = cp.arena_mut().mk_const(crate::logic::C_FST, vec![nat, s4k]);
            let snd_ns = cp.arena_mut().mk_const(crate::logic::C_SND, vec![nat, s4k]);
            let idx_eq = { let __hb_172 = cp.app_eq(fst_ns, r_rest)?; let __hb_173 = cp.fst_pair(l, nat, s4k, nz, w_nsec)?; cp.trans(__hb_172, __hb_173)? };
            let val_eq = { let __hb_170 = cp.app_eq(snd_ns, r_rest)?; let __hb_171 = cp.snd_pair(l, nat, s4k, nz, w_nsec)?; cp.trans(__hb_170, __hb_171)? };
            let m_ino_eq = { let __hb_169 = &[
                { let __hb_153 = cp.refl(w_ino)?; cp.mk_comb(bug_di, __hb_153)? },
                { let pr = cp_rec_proj_mk(cp, &ct.posix_disk_rec, 1, C_MK_POSIX_DISK, C_DISK_DURABLE_INODES, &ftys, &d_vals)?; let ri = cp.refl(w_ino)?; cp.mk_comb(pr, ri)? },
                cp.beta(w_inodes, w_ino)?,
            ]; cp.trans_chain(__hb_169)? };
            let z0 = mk_sector4k_zero(cp.arena_mut());
            let no_c = cp.arena_mut().mk_const(C_LIST_NTH_OR, vec![s4k]);
            let no_z_s = {
                let a = cp.arena_mut();
                let tv0 = a.ty_var(0);
                let l0 = ty_list(a, tv0);
                let zd = a.mk_fvar(0, tv0);
                let zh = a.mk_fvar(3, tv0);
                let zt = a.mk_fvar(4, l0);
                let cht = mk_cons(a, tv0, zh, zt);
                let lhs = mk_list_nth_or(a, tv0, zd, nz, cht);
                a.mk_eq_typed(tv0, lhs, zh)
            };
            let old_s_eq = {
                let rz0 = cp.refl(z0)?;
                let s1 = cp.app_many_eq(no_c, &[rz0, idx_eq, m_ino_eq])?;
                let s2 = cp.use_lemma(lc.list_nth_or_zero_cons, no_z_s, vec![(0, s4k)], vec![(0, s4k, z0), (3, s4k, w_osec), (4, ls4k, nil_s4k)])?;
                cp.trans(s1, s2)?
            };
            let p_mask = cp_rec_proj_mk(cp, &ct.crash_sched_rec, 1, C_MK_CRASH_SCHED, C_SCHED_SUB_MASK, &sc_ftys, &sc_vals)?;
            let p_tidx = cp_rec_proj_mk(cp, &ct.crash_sched_rec, 2, C_MK_CRASH_SCHED, C_SCHED_TEAR_IDX, &sc_ftys, &sc_vals)?;
            let p_bcut = cp_rec_proj_mk(cp, &ct.crash_sched_rec, 3, C_MK_CRASH_SCHED, C_SCHED_BYTE_CUT, &sc_ftys, &sc_vals)?;
            let mask_eq = { let __hb_148 = { let __hb_165 = cp.mk_comb(p_mask, f_ino)?; cp.mk_comb(__hb_165, idx_eq)? }; let __hb_149 = cp.beta_reduce_n(mask_f, &[w_ino, nz])?; cp.trans(__hb_148, __hb_149)? };
            let tidx_eq = { let __hb_146 = { let __hb_164 = cp.mk_comb(p_tidx, f_ino)?; cp.mk_comb(__hb_164, idx_eq)? }; let __hb_147 = cp.beta_reduce_n(idx_0, &[w_ino, nz])?; cp.trans(__hb_146, __hb_147)? };
            let bcut_eq = { let __hb_144 = { let __hb_163 = cp.mk_comb(p_bcut, f_ino)?; cp.mk_comb(__hb_163, idx_eq)? }; let __hb_145 = cp.beta_reduce_n(cut_152, &[w_ino, nz])?; cp.trans(__hb_144, __hb_145)? };
            let tear_c = cp.arena_mut().mk_const0(C_TEAR_SECTOR4K);
            let torn_eq = cp.app_many_eq(tear_c, &[old_s_eq, val_eq, mask_eq, tidx_eq, bcut_eq])?;
            let set_c = cp.arena_mut().mk_const(C_LIST_SET_AT, vec![s4k]);
            let di_bug_ino = cp.arena_mut().mk_app(di_bug, w_ino);
            let s4 = { let __hb_162 = &[cp.refl(z0)?, idx_eq, torn_eq, cp.refl(di_bug_ino)?]; cp.app_many_eq(set_c, __hb_162)? };
            let lsz_s = {
                let a = cp.arena_mut();
                let tv0 = a.ty_var(0);
                let l0 = ty_list(a, tv0);
                let zd = a.mk_fvar(0, tv0);
                let zv = a.mk_fvar(2, tv0);
                let zxs = a.mk_fvar(3, l0);
                { let __hb_160 = mk_list_set_at(a, tv0, zd, nz, zv, zxs); let __hb_161 = { let __hb_143 = mk_list_tail(a, tv0, zxs); mk_cons(a, tv0, zv, __hb_143) }; a.mk_eq_typed(l0, __hb_160, __hb_161) }
            };
            let s5 = cp.use_lemma(lc.list_set_at_zero, lsz_s, vec![(0, s4k)], vec![(0, s4k, z0), (2, s4k, torn_sec), (3, ls4k, di_bug_ino)])?;
            let lst_eq = cp.trans_chain(&[s1, s2, s3, s4, s5])?;
            let nth_c = cp.arena_mut().mk_const(crate::godel_switch::C_LIST_NTH, vec![s4k]);
            let tl_tm = mk_list_tail(cp.arena_mut(), s4k, di_bug_ino);
            { let __hb_141 = { let __hb_159 = cp.refl(nz)?; cp.app2_eq(nth_c, lst_eq, __hb_159)? }; let __hb_142 = cp_list_nth_cons_zero(cp, na, s4k, torn_sec, tl_tm)?; cp.trans(__hb_141, __hb_142)? }
        };

        // Now prove VERIFY_DISK_BLK w_h w_prev (SECTOR4K_TO_BYTES torn_sec) = NONE!
        // Because SECTOR4K_TO_BYTES torn_sec = APPEND (DISK_BLK_FRAME 0 0 w_prev [] d1) pad_all,
        // so PARSE_DISK_BLK = SOME (0, 0, w_prev, [], d1), and w_h pre_old = d0 != d1!
        let ver_torn_none = {
            // Sub-sector 0 of torn_sec is TEAR_SECTOR512 (BYTES_TO_SECTOR512 enc_old) (BYTES_TO_SECTOR512 enc_new) 152
            let t4_s = {
                let a = cp.arena_mut();
                let zo = a.mk_fvar(0, s4k);
                let zn = a.mk_fvar(1, s4k);
                let mask_ty = a.ty_fun(nat, b);
                let zm = a.mk_fvar(2, mask_ty);
                let zt = a.mk_fvar(3, nat);
                let zc = a.mk_fvar(4, nat);
                let zk = a.mk_fvar(5, nat);
                let c1 = a.mk_eq_typed(nat, zk, zt);
                let c2 = mk_nat_lt(a, nz, zc);
                let c3 = mk_nat_lt(a, zc, n512);
                let c23 = mk_c_and(a, c2, c3);
                let cond_tear = mk_c_and(a, c1, c23);
                let so = mk_sec4k_sub(a, zo, zk);
                let sn = mk_sec4k_sub(a, zn, zk);
                let tear_sub = mk_tear_sector512(a, so, sn, zc);
                let m_k = a.mk_app(zm, zk);
                let whole = mk_c_cond(a, s512, m_k, sn, so);
                let cell = mk_c_cond(a, s512, cond_tear, tear_sub, whole);
                let lam = mk_lam(a, 5, nat, cell);
                let rhs = mk_sector4k(a, lam);
                let lhs = mk_tear_sector4k(a, zo, zn, zm, zt, zc);
                a.mk_eq_typed(s4k, lhs, rhs)
            };
            let u_t4 = { let __hb_153 = vec![(0, s4k, w_osec), (1, s4k, w_nsec), (2, cp.arena_mut().ty_fun(nat, b), mask0), (3, nat, nz), (4, nat, n152)]; cp.use_lemma(ct.tear_sector4k_unfold, t4_s, vec![], __hb_153)? };
            let sub0_c = cp.arena_mut().mk_const0(C_SEC4K_SUB);
            let s4_ftys = [cp.arena_mut().ty_fun(nat, s512)];
            let (_, _, ut4_rhs) = cp.arena().dest_eq(u_t4.concl)?;
            let (_, torn_fn) = crate::logic::dest_app(cp.arena(), ut4_rhs)?;
            let sub0_1 = { let __hb_152 = &[
                { let __hb_137 = cp.app_eq(sub0_c, u_t4)?; let __hb_138 = cp.refl(nz)?; cp.mk_comb(__hb_137, __hb_138)? },
                { let pr = cp_rec_proj_mk(cp, &ct.sector4k_rec, 0, C_MK_SECTOR4K, C_SEC4K_SUB, &s4_ftys, &[torn_fn])?; let rz = cp.refl(nz)?; cp.mk_comb(pr, rz)? },
                cp.beta(torn_fn, nz)?,
            ]; cp.trans_chain(__hb_152)? };
            let (_, _, s01_rhs) = cp.arena().dest_eq(sub0_1.concl)?;
            let (ca, el) = crate::logic::dest_app(cp.arena(), s01_rhs)?;
            let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
            let sub0_2 = {
                let eq00 = cp.refl(nz)?;
                let z_lt_152 = cp.prove_nat_numeral_pos(pc, 152)?;
                let lt_152_512 = {
                    let n153 = mk_nat_numeral(cp.arena_mut(), 153);
                    let n359 = mk_nat_numeral(cp.arena_mut(), 359);
                    let sum = cp_prove_nat_add_numeral(cp, na, 153, 359)?;
                    let le_153 = cp.nat_le_from_add(na, n153, n512, n359, sum)?;
                    let one_u = cp.prove_numeral_eq_unary(na, 1)?;
                    let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
                    let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
                    let r152 = cp.refl(n152)?;
                    let a1 = cp.app2_eq(add_c, r152, one_u)?;
                    let sr = cp.nat_add_suc_r(na, n152, nz);
                    let zr = cp.nat_add_zero_r(na, n152);
                    let s_zr = cp.app_eq(suc_c, zr)?;
                    let a2 = cp.trans(sr, s_zr)?;
                    let add_152_1 = cp_prove_nat_add_numeral(cp, na, 152, 1)?;
                    let a2_s = cp.sym(a2)?;
                    let a1_s = cp.sym(a1)?;
                    let s152_eq_153 = cp.trans_chain(&[a2_s, a1_s, add_152_1])?;
                    let le_c = cp.arena_mut().mk_const0(crate::godel_switch::C_NAT_LE);
                    let r512 = cp.refl(n512)?;
                    let le_eq = cp.app2_eq(le_c, s152_eq_153, r512)?;
                    let le_s152 = cp.eq_mp_rev(le_eq, le_153)?;
                    let u_lt = cp.nat_lt_unfold(na, n152, n512);
                    cp.eq_mp_rev(u_lt, le_s152)?
                };
                let c23 = cp.conj(l, z_lt_152, lt_152_512)?;
                let c_all = cp.conj(l, eq00, c23)?;
                let ct_th = cp_cond_of_true(cp, l, s512, c_all, th, el)?;
                cp.trans(sub0_1, ct_th)?
            };

            // Reduce SEC4K_SUB (BYTES_TO_SECTOR4K enc) 0 = BYTES_TO_SECTOR512 enc
            let b2s4_sub0 = |cp: &mut CombProof<'_>, enc_tm: TermId| -> Result<Step, CombError> {
                let s = {
                    let a = cp.arena_mut();
                    let zbs = a.mk_fvar(0, bs);
                    let zk = a.mk_fvar(1, nat);
                    let n512_k = mk_nat_mul(a, zk, n512);
                    let sl = mk_list_drop(a, u8_t, n512_k, zbs);
                    { let __hb_149 = mk_bytes_to_sector4k(a, zbs); let __hb_150 = { let __hb_135 = { let __hb_31 = mk_bytes_to_sector512(a, sl); mk_lam(a, 1, nat, __hb_31) }; mk_sector4k(a, __hb_135) }; a.mk_eq_typed(s4k, __hb_149, __hb_150) }
                };
                let u = cp.use_lemma(ct.bytes_to_sector4k_unfold, s, vec![], vec![(0, bs, enc_tm)])?;
                let (_, _, urhs) = cp.arena().dest_eq(u.concl)?;
                let (_, f_tm) = crate::logic::dest_app(cp.arena(), urhs)?;
                let a1 = { let __hb_148 = &[
                    { let __hb_133 = cp.app_eq(sub0_c, u)?; let __hb_134 = cp.refl(nz)?; cp.mk_comb(__hb_133, __hb_134)? },
                    { let pr = cp_rec_proj_mk(cp, &ct.sector4k_rec, 0, C_MK_SECTOR4K, C_SEC4K_SUB, &s4_ftys, &[f_tm])?; let rz = cp.refl(nz)?; cp.mk_comb(pr, rz)? },
                    cp.beta(f_tm, nz)?,
                ]; cp.trans_chain(__hb_148)? };
                let mz = cp.nat_mul_zero_l(na, n512);
                let dz_s = {
                    let a = cp.arena_mut();
                    let tv0 = a.ty_var(0);
                    let l0 = ty_list(a, tv0);
                    let zxs = a.mk_fvar(1, l0);
                    { let __hb_147 = mk_list_drop(a, tv0, nz, zxs); a.mk_eq_typed(l0, __hb_147, zxs) }
                };
                let dr_c = cp.arena_mut().mk_const(C_LIST_DROP, vec![u8_t]);
                let b2s5_c = cp.arena_mut().mk_const0(C_BYTES_TO_SECTOR512);
                let a2 = { let __hb_146 = { let __hb_28 = { let __hb_131 = cp.refl(enc_tm)?; cp.app2_eq(dr_c, mz, __hb_131)? }; let __hb_29 = cp.use_lemma(lc.list_drop_zero, dz_s, vec![(0, u8_t)], vec![(1, bs, enc_tm)])?; cp.trans(__hb_28, __hb_29)? }; cp.app_eq(b2s5_c, __hb_146)? };
                cp.trans(a1, a2)
            };
            let s5_old = mk_bytes_to_sector512(cp.arena_mut(), enc_old);
            let s5_new = mk_bytes_to_sector512(cp.arena_mut(), enc_new);
            let t5_c = cp.arena_mut().mk_const0(C_TEAR_SECTOR512);
            let sub0_eq = { let __hb_145 = { let __hb_130 = &[b2s4_sub0(cp, enc_old)?, b2s4_sub0(cp, enc_new)?, cp.refl(n152)?]; cp.app_many_eq(t5_c, __hb_130)? }; cp.trans(
                sub0_2,__hb_145,
            )? };

            // Show SECTOR512_TO_BYTES (TEAR_SECTOR512 s5_old s5_new 152) = APPEND (DISK_BLK_FRAME 0 0 w_prev [] d1) pad512
            let hdr_old = {
                let a = cp.arena_mut();
                { let __hb_143 = a.mk_const0(C_MAGIC_WLOG); let __hb_144 = mk_disk_blk_body(a, b0, b0, w_prev, nil_b); mk_append(a, u8_t, __hb_143, __hb_144) }
            };
            let hdr_new = {
                let a = cp.arena_mut();
                { let __hb_141 = a.mk_const0(C_MAGIC_WLOG); let __hb_142 = mk_disk_blk_body(a, b1, b0, w_prev, nil_b); mk_append(a, u8_t, __hb_141, __hb_142) }
            };
            let d0_bs = mk_rep_digest128(cp.arena_mut(), d0);
            let d1_bs = mk_rep_digest128(cp.arena_mut(), d1);
            // Helper: prove enc_tm = APPEND hdr dig_bs and LIST_LEN hdr = 152
            let mk_enc_split = |cp: &mut CombProof<'_>, ep_tm: TermId, h_pre_eq: Step, dig_tm: TermId| -> Result<(Step, Step), CombError> {
                let hdr_tm = { let __hb_139 = cp.arena_mut().mk_const0(C_MAGIC_WLOG); let __hb_140 = mk_disk_blk_body(cp.arena_mut(), ep_tm, b0, w_prev, nil_b); mk_append(cp.arena_mut(), u8_t, __hb_139, __hb_140) };
                let dig_bs = mk_rep_digest128(cp.arena_mut(), dig_tm);
                let u_enc_s = {
                    let a = cp.arena_mut();
                    let zh = a.mk_fvar(0, h_ty);
                    let ze = a.mk_fvar(1, u64_t);
                    let zs = a.mk_fvar(2, u64_t);
                    let zp = a.mk_fvar(3, d128);
                    let zpl = a.mk_fvar(4, bs);
                    { let __hb_137 = mk_encode_disk_blk(a, zh, ze, zs, zp, zpl); let __hb_138 = { let __hb_129 = { let __hb_27 = mk_disk_blk_preimage(a, ze, zs, zp, zpl); a.mk_app(zh, __hb_27) }; mk_disk_blk_frame(a, ze, zs, zp, zpl, __hb_129) }; a.mk_eq_typed(bs, __hb_137, __hb_138) }
                };
                let u_frm_s = {
                    let a = cp.arena_mut();
                    let ze = a.mk_fvar(0, u64_t);
                    let zs = a.mk_fvar(1, u64_t);
                    let zp = a.mk_fvar(2, d128);
                    let zpl = a.mk_fvar(3, bs);
                    let zd = a.mk_fvar(4, d128);
                    { let __hb_135 = mk_disk_blk_frame(a, ze, zs, zp, zpl, zd); let __hb_136 = { let __hb_127 = a.mk_const0(C_MAGIC_WLOG); let __hb_128 = { let __hb_25 = mk_disk_blk_body(a, ze, zs, zp, zpl); let __hb_26 = mk_rep_digest128(a, zd); mk_append(a, u8_t, __hb_25, __hb_26) }; mk_append(a, u8_t, __hb_127, __hb_128) }; a.mk_eq_typed(bs, __hb_135, __hb_136) }
                };
                let u1 = cp.use_lemma(fr.encode_disk_blk_unfold, u_enc_s, vec![], vec![(0, h_ty, w_h), (1, u64_t, ep_tm), (2, u64_t, b0), (3, d128, w_prev), (4, bs, nil_b)])?;
                let frm_c = cp.arena_mut().mk_const0(C_DISK_BLK_FRAME);
                let u2 = { let __hb_134 = &[cp.refl(ep_tm)?, cp.refl(b0)?, cp.refl(w_prev)?, cp.refl(nil_b)?, h_pre_eq]; cp.app_many_eq(frm_c, __hb_134)? };
                let u3 = cp.use_lemma(fr.disk_blk_frame_unfold, u_frm_s, vec![], vec![(0, u64_t, ep_tm), (1, u64_t, b0), (2, d128, w_prev), (3, bs, nil_b), (4, d128, dig_tm)])?;
                let aa_s = {
                    let a = cp.arena_mut();
                    let tv0 = a.ty_var(0);
                    let l0 = ty_list(a, tv0);
                    let zx = a.mk_fvar(0, l0);
                    let zy = a.mk_fvar(1, l0);
                    let zz = a.mk_fvar(2, l0);
                    { let __hb_132 = { let __hb_126 = mk_append(a, tv0, zx, zy); mk_append(a, tv0, __hb_126, zz) }; let __hb_133 = { let __hb_125 = mk_append(a, tv0, zy, zz); mk_append(a, tv0, zx, __hb_125) }; a.mk_eq_typed(l0, __hb_132, __hb_133) }
                };
                let body_tm = mk_disk_blk_body(cp.arena_mut(), ep_tm, b0, w_prev, nil_b);
                let u4 = { let __hb_124 = { let __hb_131 = vec![(0, bs, cp.arena_mut().mk_const0(C_MAGIC_WLOG)), (1, bs, body_tm), (2, bs, dig_bs)]; cp.use_lemma(lc.list_append_assoc, aa_s, vec![(0, u8_t)], __hb_131)? }; cp.sym(__hb_124)? };
                let enc_eq = cp.trans_chain(&[u1, u2, u3, u4])?;

                // LIST_LEN hdr_tm = 152
                let u_body_s = {
                    let a = cp.arena_mut();
                    let ze = a.mk_fvar(0, u64_t);
                    let zs = a.mk_fvar(1, u64_t);
                    let zp = a.mk_fvar(2, d128);
                    let zpl = a.mk_fvar(3, bs);
                    let ep_bs = { let __hb_130 = mk_u64_to_le8(a, ze); mk_le8_to_bytes(a, __hb_130) };
                    let sq_bs = { let __hb_129 = mk_u64_to_le8(a, zs); mk_le8_to_bytes(a, __hb_129) };
                    let pv_bs = mk_rep_digest128(a, zp);
                    let pl_bs = { let __hb_128 = { let __hb_123 = { let __hb_24 = mk_list_len(a, u8_t, zpl); mk_bv32_of_nat(a, __hb_24) }; mk_u32_to_le4(a, __hb_123) }; mk_le4_to_bytes(a, __hb_128) };
                    { let __hb_126 = mk_disk_blk_body(a, ze, zs, zp, zpl); let __hb_127 = { let __hb_122 = { let __hb_23 = { let __hb_8 = mk_append(a, u8_t, pl_bs, zpl); mk_append(a, u8_t, pv_bs, __hb_8) }; mk_append(a, u8_t, sq_bs, __hb_23) }; mk_append(a, u8_t, ep_bs, __hb_122) }; a.mk_eq_typed(bs, __hb_126, __hb_127) }
                };
                let ub = cp.use_lemma(fr.disk_blk_body_unfold, u_body_s, vec![], vec![(0, u64_t, ep_tm), (1, u64_t, b0), (2, d128, w_prev), (3, bs, nil_b)])?;
                let len_c = cp.arena_mut().mk_const(C_LIST_LEN, vec![u8_t]);
                let add_c = cp.arena_mut().mk_const0(C_NAT_ADD);
                let len_app_s = {
                    let a = cp.arena_mut();
                    let tv0 = a.ty_var(0);
                    let l0 = ty_list(a, tv0);
                    let zx = a.mk_fvar(0, l0);
                    let zy = a.mk_fvar(1, l0);
                    { let __hb_124 = { let __hb_121 = mk_append(a, tv0, zx, zy); mk_list_len(a, tv0, __hb_121) }; let __hb_125 = { let __hb_119 = mk_list_len(a, tv0, zx); let __hb_120 = mk_list_len(a, tv0, zy); mk_nat_add(a, __hb_119, __hb_120) }; a.mk_eq_typed(nat, __hb_124, __hb_125) }
                };
                let n4 = mk_nat_numeral(cp.arena_mut(), 4);
                let n8 = mk_nat_numeral(cp.arena_mut(), 8);
                let b4 = ty_byte4(cp.arena_mut());
                let b8 = ty_byte8(cp.arena_mut());
                let magic = cp.arena_mut().mk_const0(C_MAGIC_WLOG);
                let ep_bs = { let __hb_123 = mk_u64_to_le8(cp.arena_mut(), ep_tm); mk_le8_to_bytes(cp.arena_mut(), __hb_123) };
                let sq_bs = { let __hb_122 = mk_u64_to_le8(cp.arena_mut(), b0); mk_le8_to_bytes(cp.arena_mut(), __hb_122) };
                let pv_bs = mk_rep_digest128(cp.arena_mut(), w_prev);
                let pl_bs = { let __hb_121 = { let __hb_118 = { let __hb_22 = mk_list_len(cp.arena_mut(), u8_t, nil_b); mk_bv32_of_nat(cp.arena_mut(), __hb_22) }; mk_u32_to_le4(cp.arena_mut(), __hb_118) }; mk_le4_to_bytes(cp.arena_mut(), __hb_121) };
                let l_magic = { let __hb_120 = { let __hb_117 = mk_list_len(cp.arena_mut(), u8_t, magic); cp.arena_mut().mk_eq_typed(nat, __hb_117, n4) }; cp.ref_thm(fr.magic_wlog_len, __hb_120) };
                let l8_s = { let a = cp.arena_mut(); let zt = a.mk_fvar(0, b8); { let __hb_119 = { let __hb_116 = mk_le8_to_bytes(a, zt); mk_list_len(a, u8_t, __hb_116) }; a.mk_eq_typed(nat, __hb_119, n8) } };
                let l_ep = { let __hb_118 = vec![(0, b8, mk_u64_to_le8(cp.arena_mut(), ep_tm))]; cp.use_lemma(fr.le8_bytes_len, l8_s, vec![], __hb_118)? };
                let l_sq = { let __hb_117 = vec![(0, b8, mk_u64_to_le8(cp.arena_mut(), b0))]; cp.use_lemma(fr.le8_bytes_len, l8_s, vec![], __hb_117)? };
                let ld128_s = { let a = cp.arena_mut(); let zd = a.mk_fvar(0, d128); { let __hb_116 = { let __hb_115 = mk_rep_digest128(a, zd); mk_list_len(a, u8_t, __hb_115) }; a.mk_eq_typed(nat, __hb_116, n128) } };
                let l_pv = cp.use_lemma(ct.digest128_len, ld128_s, vec![], vec![(0, d128, w_prev)])?;
                let l4_s = { let a = cp.arena_mut(); let zt = a.mk_fvar(0, b4); { let __hb_115 = { let __hb_114 = mk_le4_to_bytes(a, zt); mk_list_len(a, u8_t, __hb_114) }; a.mk_eq_typed(nat, __hb_115, n4) } };
                let l_pl = { let __hb_114 = vec![(0, b4, { let __hb_113 = { let __hb_21 = mk_list_len(cp.arena_mut(), u8_t, nil_b); mk_bv32_of_nat(cp.arena_mut(), __hb_21) }; mk_u32_to_le4(cp.arena_mut(), __hb_113) })]; cp.use_lemma(fr.le4_bytes_len, l4_s, vec![], __hb_114)? };
                let l_nil = cp_list_len_nil(cp, na, u8_t)?;
                let a4 = mk_append(cp.arena_mut(), u8_t, pl_bs, nil_b);
                let len_a4 = { let __hb_113 = &[cp.use_lemma(lc.list_len_append, len_app_s, vec![(0, u8_t)], vec![(0, bs, pl_bs), (1, bs, nil_b)])?, cp.app2_eq(add_c, l_pl, l_nil)?, cp.nat_add_zero_r(na, n4)]; cp.trans_chain(__hb_113)? };
                let a3 = mk_append(cp.arena_mut(), u8_t, pv_bs, a4);
                let len_a3 = { let __hb_112 = &[cp.use_lemma(lc.list_len_append, len_app_s, vec![(0, u8_t)], vec![(0, bs, pv_bs), (1, bs, a4)])?, cp.app2_eq(add_c, l_pv, len_a4)?, cp_prove_nat_add_numeral(cp, na, 128, 4)?]; cp.trans_chain(__hb_112)? };
                let a2 = mk_append(cp.arena_mut(), u8_t, sq_bs, a3);
                let len_a2 = { let __hb_111 = &[cp.use_lemma(lc.list_len_append, len_app_s, vec![(0, u8_t)], vec![(0, bs, sq_bs), (1, bs, a3)])?, cp.app2_eq(add_c, l_sq, len_a3)?, cp_prove_nat_add_numeral(cp, na, 8, 132)?]; cp.trans_chain(__hb_111)? };
                let len_b = { let __hb_110 = &[cp.app_eq(len_c, ub)?, cp.use_lemma(lc.list_len_append, len_app_s, vec![(0, u8_t)], vec![(0, bs, ep_bs), (1, bs, a2)])?, cp.app2_eq(add_c, l_ep, len_a2)?, cp_prove_nat_add_numeral(cp, na, 8, 140)?]; cp.trans_chain(__hb_110)? };
                let len_hdr = { let __hb_109 = &[cp.use_lemma(lc.list_len_append, len_app_s, vec![(0, u8_t)], vec![(0, bs, magic), (1, bs, body_tm)])?, cp.app2_eq(add_c, l_magic, len_b)?, cp_prove_nat_add_numeral(cp, na, 4, 148)?]; cp.trans_chain(__hb_109)? };
                let _ = hdr_tm;
                Ok((enc_eq, len_hdr))
            };
            let (enc_old_eq, len_hdr_old) = mk_enc_split(cp, b0, h_pre_old, d0)?;
            let (enc_new_eq, len_hdr_new) = mk_enc_split(cp, b1, h_pre_new, d1)?;

            // Build torn_enc = APPEND hdr_old d1_bs (= DISK_BLK_FRAME 0 0 w_prev [] d1)
            // Show SECTOR512_TO_BYTES (TEAR_SECTOR512 s5_old s5_new 152) = APPEND (APPEND hdr_old d1_bs) pad232
            let torn_s5 = mk_tear_sector512(cp.arena_mut(), s5_old, s5_new, n152);
            let s5_to_bs = {
                let s = {
                    let a = cp.arena_mut();
                    let zs = a.mk_fvar(0, s512);
                    let sb = a.mk_const0(C_SEC512_BYTE);
                    let f = a.mk_app(sb, zs);
                    let lhs = mk_sector512_to_bytes(a, zs);
                    let rhs = mk_tabulate_from(a, u8_t, nz, n512, f);
                    a.mk_eq_typed(bs, lhs, rhs)
                };
                cp.use_lemma(ct.sector512_to_bytes_unfold, s, vec![], vec![(0, s512, torn_s5)])?
            };
            let (_, _, s5b_rhs) = cp.arena().dest_eq(s5_to_bs.concl)?;
            let (_, torn_b_fn) = crate::logic::dest_app(cp.arena(), s5b_rhs)?;

            // Split TABULATE_FROM 0 512 torn_b_fn into [0, 152) ++ [152, 512) using 512 = 152 + 360
            let sum_512 = cp_prove_nat_add_numeral(cp, na, 152, 360)?;
            let tab_c = cp.arena_mut().mk_const(C_TABULATE_FROM, vec![u8_t]);
            let tsplit_s = {
                let a = cp.arena_mut();
                let tv0 = a.ty_var(0);
                let l0 = ty_list(a, tv0);
                let nf = a.ty_fun(nat, tv0);
                let zn = a.mk_fvar(0, nat);
                let zm = a.mk_fvar(1, nat);
                let zs = a.mk_fvar(2, nat);
                let zf = a.mk_fvar(3, nf);
                { let __hb_105 = { let __hb_111 = mk_nat_add(a, zn, zm); mk_tabulate_from(a, tv0, zs, __hb_111, zf) }; let __hb_106 = { let __hb_109 = mk_tabulate_from(a, tv0, zs, zn, zf); let __hb_110 = { let __hb_19 = mk_nat_add(a, zs, zn); mk_tabulate_from(a, tv0, __hb_19, zm, zf) }; mk_append(a, tv0, __hb_109, __hb_110) }; a.mk_eq_typed(l0, __hb_105, __hb_106) }
            };
            let split1 = { let __hb_104 = &[
                s5_to_bs,
                { let __hb_108 = &[cp.refl(nz)?, cp.sym(sum_512)?, cp.refl(torn_b_fn)?]; cp.app_many_eq(tab_c, __hb_108)? },
                { let __hb_107 = vec![(0, nat, n152), (1, nat, n360), (2, nat, nz), (3, cp.arena_mut().ty_fun(nat, u8_t), torn_b_fn)]; cp.use_lemma(lc.tabulate_from_split, tsplit_s, vec![(0, u8_t)], __hb_107)? },
            ]; cp.trans_chain(__hb_104)? };
            // Reduce 0 + 152 = 152 in second tabulate
            let z_152 = cp.nat_add_zero_l(na, n152);
            let app_u8_c = cp.arena_mut().mk_const(C_APPEND, vec![u8_t]);
            let t_left = mk_tabulate_from(cp.arena_mut(), u8_t, nz, n152, torn_b_fn);
            let split1b = { let __hb_103 = { let __hb_105 = cp.refl(t_left)?; let __hb_106 = { let __hb_18 = &[z_152, cp.refl(n360)?, cp.refl(torn_b_fn)?]; cp.app_many_eq(tab_c, __hb_18)? }; cp.app2_eq(app_u8_c, __hb_105, __hb_106)? }; cp.trans(
                split1,__hb_103,
            )? };

            // Helper: SEC512_BYTE torn_s5 i = COND (i < 152) (LIST_NTH_OR 0 i enc_old) (LIST_NTH_OR 0 i enc_new)
            let s5_ftys = [cp.arena_mut().ty_fun(nat, u8_t)];
            let eval_torn_byte = |cp: &mut CombProof<'_>, idx_tm: TermId| -> Result<Step, CombError> {
                let t5_s = {
                    let a = cp.arena_mut();
                    let zo = a.mk_fvar(0, s512);
                    let zn = a.mk_fvar(1, s512);
                    let zc = a.mk_fvar(2, nat);
                    let zi = a.mk_fvar(3, nat);
                    let lt = mk_nat_lt(a, zi, zc);
                    let bn = mk_sec512_byte(a, zn, zi);
                    let bo = mk_sec512_byte(a, zo, zi);
                    let cnd = mk_c_cond(a, u8_t, lt, bn, bo);
                    let lam = mk_lam(a, 3, nat, cnd);
                    let rhs = mk_sector512(a, lam);
                    let lhs = mk_tear_sector512(a, zo, zn, zc);
                    a.mk_eq_typed(s512, lhs, rhs)
                };
                let u = cp.use_lemma(ct.tear_sector512_unfold, t5_s, vec![], vec![(0, s512, s5_old), (1, s512, s5_new), (2, nat, n152)])?;
                let (_, _, urhs) = cp.arena().dest_eq(u.concl)?;
                let (_, tf) = crate::logic::dest_app(cp.arena(), urhs)?;
                let sb_c = cp.arena_mut().mk_const0(C_SEC512_BYTE);
                let b1 = {
                    let a1 = cp.app_eq(sb_c, u)?;
                    let ri1 = cp.refl(idx_tm)?;
                    let c1 = cp.mk_comb(a1, ri1)?;
                    let pr = cp_rec_proj_mk(cp, &ct.sector512_rec, 0, C_MK_SECTOR512, C_SEC512_BYTE, &s5_ftys, &[tf])?;
                    let ri2 = cp.refl(idx_tm)?;
                    let c2 = cp.mk_comb(pr, ri2)?;
                    let b_tf = cp.beta(tf, idx_tm)?;
                    cp.trans_chain(&[c1, c2, b_tf])?
                };
                let b2s5_byte = |cp: &mut CombProof<'_>, enc_tm: TermId| -> Result<Step, CombError> {
                    let s = {
                        let a = cp.arena_mut();
                        let zbs = a.mk_fvar(0, bs);
                        let zi = a.mk_fvar(1, nat);
                        { let __hb_98 = mk_bytes_to_sector512(a, zbs); let __hb_99 = { let __hb_100 = { let __hb_15 = mk_list_nth_or(a, u8_t, u8_0, zi, zbs); mk_lam(a, 1, nat, __hb_15) }; mk_sector512(a, __hb_100) }; a.mk_eq_typed(s512, __hb_98, __hb_99) }
                    };
                    let u2 = cp.use_lemma(ct.bytes_to_sector512_unfold, s, vec![], vec![(0, bs, enc_tm)])?;
                    let (_, _, ur2) = cp.arena().dest_eq(u2.concl)?;
                    let (_, f2) = crate::logic::dest_app(cp.arena(), ur2)?;
                    { let __hb_97 = &[
                        { let __hb_98 = cp.app_eq(sb_c, u2)?; let __hb_99 = cp.refl(idx_tm)?; cp.mk_comb(__hb_98, __hb_99)? },
                        { let pr = cp_rec_proj_mk(cp, &ct.sector512_rec, 0, C_MK_SECTOR512, C_SEC512_BYTE, &s5_ftys, &[f2])?; let ri = cp.refl(idx_tm)?; cp.mk_comb(pr, ri)? },
                        cp.beta(f2, idx_tm)?,
                    ]; cp.trans_chain(__hb_97) }
                };
                let cond_c = cp.arena_mut().mk_const(C_COND, vec![u8_t]);
                let lt_tm = mk_nat_lt(cp.arena_mut(), idx_tm, n152);
                let r_lt = cp.refl(lt_tm)?;
                let bn = b2s5_byte(cp, enc_new)?;
                let bo = b2s5_byte(cp, enc_old)?;
                let c_eq = cp.app_many_eq(cond_c, &[r_lt, bn, bo])?;
                cp.trans(b1, c_eq)
            };

            // Left part: TABULATE_FROM 0 152 torn_b_fn = hdr_old
            let text_s = {
                let a = cp.arena_mut();
                let tv0 = a.ty_var(0);
                let l0 = ty_list(a, tv0);
                let nf = a.ty_fun(nat, tv0);
                let zn = a.mk_fvar(0, nat);
                let zs = a.mk_fvar(1, nat);
                let zf = a.mk_fvar(2, nf);
                let zg = a.mk_fvar(3, nf);
                let zi = a.mk_fvar(4, nat);
                let hyp = { let __hb_95 = { let __hb_94 = mk_nat_lt(a, zi, zn); let __hb_95 = { let __hb_12 = { let __hb_3 = mk_nat_add(a, zs, zi); a.mk_app(zf, __hb_3) }; let __hb_13 = { let __hb_2 = mk_nat_add(a, zs, zi); a.mk_app(zg, __hb_2) }; a.mk_eq_typed(tv0, __hb_12, __hb_13) }; mk_c_imp(a, __hb_94, __hb_95) }; mk_c_forall(a, 4, nat, __hb_95) };
                { let __hb_94 = { let __hb_92 = mk_tabulate_from(a, tv0, zs, zn, zf); let __hb_93 = mk_tabulate_from(a, tv0, zs, zn, zg); a.mk_eq_typed(l0, __hb_92, __hb_93) }; mk_c_imp(a, hyp, __hb_94) }
            };
            let new_fn = { let __hb_93 = { let __hb_91 = cp.arena_mut().mk_fvar(65, nat); mk_list_nth_or(cp.arena_mut(), u8_t, u8_0, __hb_91, enc_new) }; mk_lam(cp.arena_mut(), 65, nat, __hb_93) };
            let left_eq = {
                let vi = cp.arena_mut().mk_fvar(66, nat);
                let lt_tm = mk_nat_lt(cp.arena_mut(), vi, n152);
                let h_lt = cp.assume(lt_tm);
                let zi = mk_nat_add(cp.arena_mut(), nz, vi);
                let z_eq = cp.nat_add_zero_l(na, vi);
                let lt_zi = { let __hb_90 = { let __hb_91 = cp.arena_mut().mk_const0(crate::godel_switch::C_NAT_LT); let __hb_92 = cp.refl(n152)?; cp.app2_eq(__hb_91, z_eq, __hb_92)? }; cp.eq_mp_rev(__hb_90, h_lt)? };
                let ev = eval_torn_byte(cp, zi)?;
                let (_, _, ev_rhs) = cp.arena().dest_eq(ev.concl)?;
                let (ca, el) = crate::logic::dest_app(cp.arena(), ev_rhs)?;
                let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
                let pt = { let __hb_90 = &[ev, cp_cond_of_true(cp, l, u8_t, lt_zi, th, el)?, { let __hb_89 = cp.beta(new_fn, zi)?; cp.sym(__hb_89)? }]; cp.trans_chain(__hb_90)? };
                let all_i = { let __hb_89 = cp.disch(l, lt_tm, pt)?; cp.forall_intro(l, 66, nat, __hb_89)? };
                let e1 = { let __hb_88 = { let __hb_88 = vec![(0, nat, n152), (1, nat, nz), (2, cp.arena_mut().ty_fun(nat, u8_t), torn_b_fn), (3, cp.arena_mut().ty_fun(nat, u8_t), new_fn)]; cp.use_lemma(lc.tabulate_from_ext, text_s, vec![(0, u8_t)], __hb_88)? }; cp.mp(l, __hb_88, all_i)? };
                let sum_280 = cp_prove_nat_add_numeral(cp, na, 152, 128)?;
                let ld128_s = { let a = cp.arena_mut(); let zd = a.mk_fvar(0, d128); { let __hb_87 = { let __hb_87 = mk_rep_digest128(a, zd); mk_list_len(a, u8_t, __hb_87) }; a.mk_eq_typed(nat, __hb_87, n128) } };
                let len_d1 = cp.use_lemma(ct.digest128_len, ld128_s, vec![], vec![(0, d128, d1)])?;
                let len_app_s = { let a = cp.arena_mut(); let tv0 = a.ty_var(0); let l0 = ty_list(a, tv0); let zx = a.mk_fvar(0, l0); let zy = a.mk_fvar(1, l0); { let __hb_85 = { let __hb_86 = mk_append(a, tv0, zx, zy); mk_list_len(a, tv0, __hb_86) }; let __hb_86 = { let __hb_84 = mk_list_len(a, tv0, zx); let __hb_85 = mk_list_len(a, tv0, zy); mk_nat_add(a, __hb_84, __hb_85) }; a.mk_eq_typed(nat, __hb_85, __hb_86) } };
                let len_enc_new = { let __hb_84 = &[
                    { let __hb_83 = cp.arena_mut().mk_const(C_LIST_LEN, vec![u8_t]); cp.app_eq(__hb_83, enc_new_eq)? },
                    cp.use_lemma(lc.list_len_append, len_app_s, vec![(0, u8_t)], vec![(0, bs, hdr_new), (1, bs, d1_bs)])?,
                    { let __hb_82 = cp.arena_mut().mk_const0(C_NAT_ADD); cp.app2_eq(__hb_82, len_hdr_new, len_d1)? },
                    sum_280,
                ]; cp.trans_chain(__hb_84)? };
                let tlno_s = {
                    let a = cp.arena_mut();
                    let tv0 = a.ty_var(0);
                    let l0 = ty_list(a, tv0);
                    let zd = a.mk_fvar(0, tv0);
                    let zxs = a.mk_fvar(1, l0);
                    let zi = a.mk_fvar(4, nat);
                    let ln = mk_list_len(a, tv0, zxs);
                    let nth_t = mk_list_nth_or(a, tv0, zd, zi, zxs);
                    let f = mk_lam(a, 4, nat, nth_t);
                    let lhs = mk_tabulate_from(a, tv0, nz, ln, f);
                    a.mk_eq_typed(l0, lhs, zxs)
                };
                let tab_enc_new = cp.use_lemma(lc.tabulate_list_nth_or, tlno_s, vec![(0, u8_t)], vec![(0, u8_t, u8_0), (1, bs, enc_new)])?;
                let sp_new = { let __hb_82 = &[
                    cp.sym(tab_enc_new)?,
                    { let __hb_79 = &[cp.refl(nz)?, len_enc_new, cp.refl(new_fn)?]; cp.app_many_eq(tab_c, __hb_79)? },
                    { let __hb_78 = &[cp.refl(nz)?, cp.sym(sum_280)?, cp.refl(new_fn)?]; cp.app_many_eq(tab_c, __hb_78)? },
                    { let __hb_77 = vec![(0, nat, n152), (1, nat, n128), (2, nat, nz), (3, cp.arena_mut().ty_fun(nat, u8_t), new_fn)]; cp.use_lemma(lc.tabulate_from_split, tsplit_s, vec![(0, u8_t)], __hb_77)? },
                ]; cp.trans_chain(__hb_82)? };
                let t_new_152 = mk_tabulate_from(cp.arena_mut(), u8_t, nz, n152, new_fn);
                let t_new_128 = { let __hb_81 = mk_nat_add(cp.arena_mut(), nz, n152); mk_tabulate_from(cp.arena_mut(), u8_t, __hb_81, n128, new_fn) };
                let tlen_s = {
                    let a = cp.arena_mut();
                    let tv0 = a.ty_var(0);
                    let nf = a.ty_fun(nat, tv0);
                    let zn = a.mk_fvar(0, nat);
                    let zs = a.mk_fvar(1, nat);
                    let zf = a.mk_fvar(2, nf);
                    { let __hb_80 = { let __hb_76 = mk_tabulate_from(a, tv0, zs, zn, zf); mk_list_len(a, tv0, __hb_76) }; a.mk_eq_typed(nat, __hb_80, zn) }
                };
                let len_t_new_152 = { let __hb_79 = vec![(0, nat, n152), (1, nat, nz), (2, cp.arena_mut().ty_fun(nat, u8_t), new_fn)]; cp.use_lemma(lc.tabulate_from_len, tlen_s, vec![(0, u8_t)], __hb_79)? };
                let tk_s = { let a = cp.arena_mut(); let tv0 = a.ty_var(0); let l0 = ty_list(a, tv0); let zx = a.mk_fvar(0, l0); let zy = a.mk_fvar(1, l0); { let __hb_78 = { let __hb_74 = mk_list_len(a, tv0, zx); let __hb_75 = mk_append(a, tv0, zx, zy); mk_list_take(a, tv0, __hb_74, __hb_75) }; a.mk_eq_typed(l0, __hb_78, zx) } };
                let tk_c = cp.arena_mut().mk_const(C_LIST_TAKE, vec![u8_t]);
                let lhs_tk = { let __hb_72 = { let __hb_77 = cp.sym(len_t_new_152)?; cp.app2_eq(tk_c, __hb_77, sp_new)? }; let __hb_73 = cp.use_lemma(lc.list_take_append_len, tk_s, vec![(0, u8_t)], vec![(0, bs, t_new_152), (1, bs, t_new_128)])?; cp.trans(__hb_72, __hb_73)? };
                let rhs_tk = { let __hb_70 = { let __hb_76 = cp.sym(len_hdr_new)?; cp.app2_eq(tk_c, __hb_76, enc_new_eq)? }; let __hb_71 = cp.use_lemma(lc.list_take_append_len, tk_s, vec![(0, u8_t)], vec![(0, bs, hdr_new), (1, bs, d1_bs)])?; cp.trans(__hb_70, __hb_71)? };
                { let __hb_75 = &[e1, cp.sym(lhs_tk)?, rhs_tk]; cp.trans_chain(__hb_75)? }
            };

            let n232 = mk_nat_numeral(cp.arena_mut(), 232);
            let sum_360 = cp_prove_nat_add_numeral(cp, na, 128, 232)?;
            let old_fn = { let __hb_74 = { let __hb_69 = cp.arena_mut().mk_fvar(65, nat); mk_list_nth_or(cp.arena_mut(), u8_t, u8_0, __hb_69, enc_old) }; mk_lam(cp.arena_mut(), 65, nat, __hb_74) };
            let right_sp = { let __hb_73 = &[
                { let __hb_68 = &[cp.refl(n152)?, cp.sym(sum_360)?, cp.refl(torn_b_fn)?]; cp.app_many_eq(tab_c, __hb_68)? },
                { let __hb_67 = vec![(0, nat, n128), (1, nat, n232), (2, nat, n152), (3, cp.arena_mut().ty_fun(nat, u8_t), torn_b_fn)]; cp.use_lemma(lc.tabulate_from_split, tsplit_s, vec![(0, u8_t)], __hb_67)? },
            ]; cp.trans_chain(__hb_73)? };
            let pad232 = { let __hb_72 = mk_nat_add(cp.arena_mut(), n152, n128); mk_tabulate_from(cp.arena_mut(), u8_t, __hb_72, n232, torn_b_fn) };
            let mid_d0 = {
                let vi = cp.arena_mut().mk_fvar(67, nat);
                let lt_tm = mk_nat_lt(cp.arena_mut(), vi, n128);
                let _h_lt = cp.assume(lt_tm);
                let si = mk_nat_add(cp.arena_mut(), n152, vi);
                let not_lt = {
                    let lts = mk_nat_lt(cp.arena_mut(), si, n152);
                    let h = cp.assume(lts);
                    let le_ssi = { let __hb_71 = cp.nat_lt_unfold(na, si, n152); cp.eq_mp(__hb_71, h)? };
                    let ex_d = { let __hb_66 = { let __hb_70 = mk_nat_suc(cp.arena_mut(), si); cp.nat_le_unfold(na, __hb_70, n152) }; cp.eq_mp(__hb_66, le_ssi)? };
                    let vd = cp.arena_mut().mk_fvar(68, nat);
                    let sum_tm = { let __hb_69 = { let __hb_65 = mk_nat_suc(cp.arena_mut(), si); mk_nat_add(cp.arena_mut(), __hb_65, vd) }; cp.arena_mut().mk_eq_typed(nat, __hb_69, n152) };
                    let hd = cp.assume(sum_tm);
                    let suc_c = cp.arena_mut().mk_const0(C_NAT_SUC);
                    let e1 = cp.nat_add_suc_l(na, si, vd);
                    let e2 = { let __hb_68 = cp.nat_add_assoc(na, n152, vi, vd); cp.app_eq(suc_c, __hb_68)? };
                    let e3 = { let __hb_64 = { let __hb_67 = mk_nat_add(cp.arena_mut(), vi, vd); cp.nat_add_suc_r(na, n152, __hb_67) }; cp.sym(__hb_64)? };
                    let e4 = { let __hb_66 = &[cp.sym(e3)?, cp.sym(e2)?, cp.sym(e1)?, hd, { let __hb_63 = cp.nat_add_zero_r(na, n152); cp.sym(__hb_63)? }]; cp.trans_chain(__hb_66)? };
                    let c_eq = { let __hb_65 = { let __hb_62 = mk_nat_add(cp.arena_mut(), vi, vd); mk_nat_suc(cp.arena_mut(), __hb_62) }; cp.nat_add_cancel_l(na, n152, __hb_65, nz, e4)? };
                    let fls = { let __hb_64 = { let __hb_61 = mk_nat_add(cp.arena_mut(), vi, vd); cp.nat_suc_neq_zero(nl, __hb_61) }; cp.not_elim(l, __hb_64, c_eq)? };
                    let fls_e = cp.exists_elim(l, ex_d, 68, nat, fls)?;
                    cp.not_intro(l, lts, fls_e)?
                };
                let ev = eval_torn_byte(cp, si)?;
                let (_, _, ev_rhs) = cp.arena().dest_eq(ev.concl)?;
                let (ca, el) = crate::logic::dest_app(cp.arena(), ev_rhs)?;
                let (_, th) = crate::logic::dest_app(cp.arena(), ca)?;
                let pt = { let __hb_63 = &[ev, cp_cond_of_false(cp, l, u8_t, not_lt, th, el)?, { let __hb_60 = cp.beta(old_fn, si)?; cp.sym(__hb_60)? }]; cp.trans_chain(__hb_63)? };
                let all_i = { let __hb_62 = cp.disch(l, lt_tm, pt)?; cp.forall_intro(l, 67, nat, __hb_62)? };
                let e1 = { let __hb_61 = { let __hb_59 = vec![(0, nat, n128), (1, nat, n152), (2, cp.arena_mut().ty_fun(nat, u8_t), torn_b_fn), (3, cp.arena_mut().ty_fun(nat, u8_t), old_fn)]; cp.use_lemma(lc.tabulate_from_ext, text_s, vec![(0, u8_t)], __hb_59)? }; cp.mp(l, __hb_61, all_i)? };

                let sum_280 = cp_prove_nat_add_numeral(cp, na, 152, 128)?;
                let ld128_s = { let a = cp.arena_mut(); let zd = a.mk_fvar(0, d128); { let __hb_60 = { let __hb_58 = mk_rep_digest128(a, zd); mk_list_len(a, u8_t, __hb_58) }; a.mk_eq_typed(nat, __hb_60, n128) } };
                let len_d0 = cp.use_lemma(ct.digest128_len, ld128_s, vec![], vec![(0, d128, d0)])?;
                let len_app_s = { let a = cp.arena_mut(); let tv0 = a.ty_var(0); let l0 = ty_list(a, tv0); let zx = a.mk_fvar(0, l0); let zy = a.mk_fvar(1, l0); { let __hb_58 = { let __hb_57 = mk_append(a, tv0, zx, zy); mk_list_len(a, tv0, __hb_57) }; let __hb_59 = { let __hb_55 = mk_list_len(a, tv0, zx); let __hb_56 = mk_list_len(a, tv0, zy); mk_nat_add(a, __hb_55, __hb_56) }; a.mk_eq_typed(nat, __hb_58, __hb_59) } };
                let len_enc_old = { let __hb_57 = &[
                    { let __hb_54 = cp.arena_mut().mk_const(C_LIST_LEN, vec![u8_t]); cp.app_eq(__hb_54, enc_old_eq)? },
                    cp.use_lemma(lc.list_len_append, len_app_s, vec![(0, u8_t)], vec![(0, bs, hdr_old), (1, bs, d0_bs)])?,
                    { let __hb_53 = cp.arena_mut().mk_const0(C_NAT_ADD); cp.app2_eq(__hb_53, len_hdr_old, len_d0)? },
                    sum_280,
                ]; cp.trans_chain(__hb_57)? };
                let tlno_s = {
                    let a = cp.arena_mut();
                    let tv0 = a.ty_var(0);
                    let l0 = ty_list(a, tv0);
                    let zd = a.mk_fvar(0, tv0);
                    let zxs = a.mk_fvar(1, l0);
                    let zi = a.mk_fvar(4, nat);
                    let ln = mk_list_len(a, tv0, zxs);
                    let nth_t = mk_list_nth_or(a, tv0, zd, zi, zxs);
                    let f = mk_lam(a, 4, nat, nth_t);
                    let lhs = mk_tabulate_from(a, tv0, nz, ln, f);
                    a.mk_eq_typed(l0, lhs, zxs)
                };
                let tab_enc_old = cp.use_lemma(lc.tabulate_list_nth_or, tlno_s, vec![(0, u8_t)], vec![(0, u8_t, u8_0), (1, bs, enc_old)])?;
                let sp_old = { let __hb_55 = &[
                    cp.sym(tab_enc_old)?,
                    { let __hb_50 = &[cp.refl(nz)?, len_enc_old, cp.refl(old_fn)?]; cp.app_many_eq(tab_c, __hb_50)? },
                    { let __hb_49 = &[cp.refl(nz)?, cp.sym(sum_280)?, cp.refl(old_fn)?]; cp.app_many_eq(tab_c, __hb_49)? },
                    { let __hb_48 = vec![(0, nat, n152), (1, nat, n128), (2, nat, nz), (3, cp.arena_mut().ty_fun(nat, u8_t), old_fn)]; cp.use_lemma(lc.tabulate_from_split, tsplit_s, vec![(0, u8_t)], __hb_48)? },
                ]; cp.trans_chain(__hb_55)? };
                let t_old_152 = mk_tabulate_from(cp.arena_mut(), u8_t, nz, n152, old_fn);
                let t_old_128_z = { let __hb_54 = mk_nat_add(cp.arena_mut(), nz, n152); mk_tabulate_from(cp.arena_mut(), u8_t, __hb_54, n128, old_fn) };
                let tlen_s = { let a = cp.arena_mut(); let tv0 = a.ty_var(0); let nf = a.ty_fun(nat, tv0); let zn = a.mk_fvar(0, nat); let zs = a.mk_fvar(1, nat); let zf = a.mk_fvar(2, nf); { let __hb_53 = { let __hb_47 = mk_tabulate_from(a, tv0, zs, zn, zf); mk_list_len(a, tv0, __hb_47) }; a.mk_eq_typed(nat, __hb_53, zn) } };
                let len_t_old_152 = { let __hb_52 = vec![(0, nat, n152), (1, nat, nz), (2, cp.arena_mut().ty_fun(nat, u8_t), old_fn)]; cp.use_lemma(lc.tabulate_from_len, tlen_s, vec![(0, u8_t)], __hb_52)? };
                let dr_s = { let a = cp.arena_mut(); let tv0 = a.ty_var(0); let l0 = ty_list(a, tv0); let zx = a.mk_fvar(0, l0); let zy = a.mk_fvar(1, l0); { let __hb_51 = { let __hb_45 = mk_list_len(a, tv0, zx); let __hb_46 = mk_append(a, tv0, zx, zy); mk_list_drop(a, tv0, __hb_45, __hb_46) }; a.mk_eq_typed(l0, __hb_51, zy) } };
                let dr_c = cp.arena_mut().mk_const(C_LIST_DROP, vec![u8_t]);
                let lhs_dr = { let __hb_43 = { let __hb_50 = cp.sym(len_t_old_152)?; cp.app2_eq(dr_c, __hb_50, sp_old)? }; let __hb_44 = cp.use_lemma(lc.list_drop_append_len, dr_s, vec![(0, u8_t)], vec![(0, bs, t_old_152), (1, bs, t_old_128_z)])?; cp.trans(__hb_43, __hb_44)? };
                let rhs_dr = { let __hb_41 = { let __hb_49 = cp.sym(len_hdr_old)?; cp.app2_eq(dr_c, __hb_49, enc_old_eq)? }; let __hb_42 = cp.use_lemma(lc.list_drop_append_len, dr_s, vec![(0, u8_t)], vec![(0, bs, hdr_old), (1, bs, d0_bs)])?; cp.trans(__hb_41, __hb_42)? };
                let z152_eq = { let __hb_48 = &[cp.nat_add_zero_l(na, n152), cp.refl(n128)?, cp.refl(old_fn)?]; cp.app_many_eq(tab_c, __hb_48)? };
                { let __hb_47 = &[e1, cp.sym(z152_eq)?, cp.sym(lhs_dr)?, rhs_dr]; cp.trans_chain(__hb_47)? }
            };

            let s5_torn_bs = { let __hb_46 = &[
                split1b,
                { let __hb_40 = { let __hb_9 = { let __hb_1 = cp.refl(pad232)?; cp.app2_eq(app_u8_c, mid_d0, __hb_1)? }; cp.trans(right_sp, __hb_9)? }; cp.app2_eq(app_u8_c, left_eq, __hb_40)? },
            ]; cp.trans_chain(__hb_46)? };
            let aa_s = { let a = cp.arena_mut(); let tv0 = a.ty_var(0); let l0 = ty_list(a, tv0); let zx = a.mk_fvar(0, l0); let zy = a.mk_fvar(1, l0); let zz = a.mk_fvar(2, l0); { let __hb_44 = { let __hb_39 = mk_append(a, tv0, zx, zy); mk_append(a, tv0, __hb_39, zz) }; let __hb_45 = { let __hb_38 = mk_append(a, tv0, zy, zz); mk_append(a, tv0, zx, __hb_38) }; a.mk_eq_typed(l0, __hb_44, __hb_45) } };
            let magic = cp.arena_mut().mk_const0(C_MAGIC_WLOG);
            let body_new = mk_disk_blk_body(cp.arena_mut(), b1, b0, w_prev, nil_b);
            let frm_torn = mk_disk_blk_frame(cp.arena_mut(), b1, b0, w_prev, nil_b, d0);
            let u_frm_torn = {
                let s = { let a = cp.arena_mut(); let ze = a.mk_fvar(0, u64_t); let zs = a.mk_fvar(1, u64_t); let zp = a.mk_fvar(2, d128); let zpl = a.mk_fvar(3, bs); let zd = a.mk_fvar(4, d128); { let __hb_42 = mk_disk_blk_frame(a, ze, zs, zp, zpl, zd); let __hb_43 = { let __hb_37 = { let __hb_7 = mk_disk_blk_body(a, ze, zs, zp, zpl); let __hb_8 = mk_rep_digest128(a, zd); mk_append(a, u8_t, __hb_7, __hb_8) }; mk_append(a, u8_t, magic, __hb_37) }; a.mk_eq_typed(bs, __hb_42, __hb_43) } };
                cp.use_lemma(fr.disk_blk_frame_unfold, s, vec![], vec![(0, u64_t, b1), (1, u64_t, b0), (2, d128, w_prev), (3, bs, nil_b), (4, d128, d0)])?
            };
            let hdr_d0_eq_frm = { let __hb_40 = cp.use_lemma(lc.list_append_assoc, aa_s, vec![(0, u8_t)], vec![(0, bs, magic), (1, bs, body_new), (2, bs, d0_bs)])?; let __hb_41 = cp.sym(u_frm_torn)?; cp.trans(__hb_40,__hb_41,
            )? };
            let s5_torn_frm = { let __hb_39 = &[
                s5_torn_bs,
                { let __hb_36 = cp.use_lemma(lc.list_append_assoc, aa_s, vec![(0, u8_t)], vec![(0, bs, hdr_new), (1, bs, d0_bs), (2, bs, pad232)])?; cp.sym(__hb_36)? },
                { let __hb_35 = cp.refl(pad232)?; cp.app2_eq(app_u8_c, hdr_d0_eq_frm, __hb_35)? },
            ]; cp.trans_chain(__hb_39)? }; // SECTOR512_TO_BYTES torn_s5 = APPEND frm_torn pad232

            // Now unfold SECTOR4K_TO_BYTES torn_sec = APPEND (SECTOR512_TO_BYTES (SEC4K_SUB torn_sec 0)) rest7
            let rest7 = {
                let mut cur = { let __hb_38 = { let __hb_34 = mk_nat_numeral(cp.arena_mut(), 7); mk_sec4k_sub(cp.arena_mut(), torn_sec, __hb_34) }; mk_sector512_to_bytes(cp.arena_mut(), __hb_38) };
                for k in (1..7).rev() {
                    let nk = mk_nat_numeral(cp.arena_mut(), k);
                    let c = { let __hb_37 = mk_sec4k_sub(cp.arena_mut(), torn_sec, nk); mk_sector512_to_bytes(cp.arena_mut(), __hb_37) };
                    cur = mk_append(cp.arena_mut(), u8_t, c, cur);
                }
                cur
            };
            let u_s4b = {
                let s = {
                    let a = cp.arena_mut();
                    let zs = a.mk_fvar(0, s4k);
                    let mut cur = { let __hb_36 = { let __hb_33 = mk_nat_numeral(a, 7); mk_sec4k_sub(a, zs, __hb_33) }; mk_sector512_to_bytes(a, __hb_36) };
                    for k in (0..7).rev() {
                        let c = { let __hb_35 = { let __hb_32 = mk_nat_numeral(a, k); mk_sec4k_sub(a, zs, __hb_32) }; mk_sector512_to_bytes(a, __hb_35) };
                        cur = mk_append(a, u8_t, c, cur);
                    }
                    { let __hb_34 = mk_sector4k_to_bytes(a, zs); a.mk_eq_typed(bs, __hb_34, cur) }
                };
                cp.use_lemma(ct.sector4k_to_bytes_unfold, s, vec![], vec![(0, s4k, torn_sec)])?
            };
            let s5b_c = cp.arena_mut().mk_const0(C_SECTOR512_TO_BYTES);
            let pad_all = mk_append(cp.arena_mut(), u8_t, pad232, rest7);
            let raw_torn_eq = { let __hb_33 = &[
                u_s4b,
                { let __hb_30 = { let __hb_6 = cp.app_eq(s5b_c, sub0_eq)?; cp.trans(__hb_6, s5_torn_frm)? }; let __hb_31 = cp.refl(rest7)?; cp.app2_eq(app_u8_c, __hb_30, __hb_31)? },
                cp.use_lemma(lc.list_append_assoc, aa_s, vec![(0, u8_t)], vec![(0, bs, frm_torn), (1, bs, pad232), (2, bs, rest7)])?,
            ]; cp.trans_chain(__hb_33)? }; // SECTOR4K_TO_BYTES torn_sec = APPEND frm_torn pad_all

            // Apply parse_disk_blk_frame to get PARSE_DISK_BLK (SECTOR4K_TO_BYTES torn_sec) = SOME (0, 0, w_prev, [], d1)
            let bv32_mod = cp.arena_mut().mk_const0(C_BV32_MOD);
            let l_nil = cp_list_len_nil(cp, na, u8_t)?;
            let mod_pos = { let __hb_32 = mk_nat_lt(cp.arena_mut(), nz, bv32_mod); cp.ref_thm(bv.bv32.mod_pos, __hb_32) };
            let lt_nil = { let __hb_29 = { let __hb_30 = cp.arena_mut().mk_const0(crate::godel_switch::C_NAT_LT); let __hb_31 = cp.refl(bv32_mod)?; cp.app2_eq(__hb_30, l_nil, __hb_31)? }; cp.eq_mp_rev(__hb_29, mod_pos)? };
            let pfrm_s = {
                let a = cp.arena_mut();
                let ze = a.mk_fvar(0, u64_t);
                let zs = a.mk_fvar(1, u64_t);
                let zp = a.mk_fvar(2, d128);
                let zpl = a.mk_fvar(3, bs);
                let zd = a.mk_fvar(4, d128);
                let zpad = a.mk_fvar(5, bs);
                let zt = { let __hb_29 = { let __hb_28 = { let __hb_5 = mk_pair(a, bs, d128, zpl, zd); mk_pair(a, d128, p3_ty, zp, __hb_5) }; mk_pair(a, u64_t, p2_ty, zs, __hb_28) }; mk_pair(a, u64_t, p1_ty, ze, __hb_29) };
                { let __hb_27 = { let __hb_27 = mk_list_len(a, u8_t, zpl); mk_nat_lt(a, __hb_27, bv32_mod) }; let __hb_28 = { let __hb_25 = { let __hb_4 = { let __hb_0 = mk_disk_blk_frame(a, ze, zs, zp, zpl, zd); mk_append(a, u8_t, __hb_0, zpad) }; mk_parse_disk_blk(a, __hb_4) }; let __hb_26 = mk_some(a, parsed_t, zt); a.mk_eq_typed(opt_p, __hb_25, __hb_26) }; mk_c_imp(a, __hb_27, __hb_28) }
            };
            let parse_frm = { let __hb_26 = cp.use_lemma(fr.parse_disk_blk_frame, pfrm_s, vec![], vec![(0, u64_t, b1), (1, u64_t, b0), (2, d128, w_prev), (3, bs, nil_b), (4, d128, d0), (5, bs, pad_all)])?; cp.mp(
                l,__hb_26,
                lt_nil,
            )? };
            let parse_torn = { let __hb_24 = { let __hb_25 = cp.arena_mut().mk_const0(C_PARSE_DISK_BLK); cp.app_eq(__hb_25, raw_torn_eq)? }; cp.trans(__hb_24, parse_frm)? };
            let tup = {
                let a = cp.arena_mut();
                { let __hb_24 = { let __hb_23 = { let __hb_3 = mk_pair(a, bs, d128, nil_b, d0); mk_pair(a, d128, p3_ty, w_prev, __hb_3) }; mk_pair(a, u64_t, p2_ty, b0, __hb_23) }; mk_pair(a, u64_t, p1_ty, b1, __hb_24) }
            };

            // Unfold VERIFY_DISK_BLK w_h w_prev (SECTOR4K_TO_BYTES torn_sec) and show digest check fails (d0 != d1)!
            let raw_torn = mk_sector4k_to_bytes(cp.arena_mut(), torn_sec);
            let vu_s = {
                let a = cp.arena_mut();
                let zh = a.mk_fvar(0, h_ty);
                let zp = a.mk_fvar(1, d128);
                let zraw = a.mk_fvar(2, bs);
                let zt = a.mk_fvar(3, parsed_t);
                let ep = mk_fst(a, u64_t, p1_ty, zt);
                let r1 = mk_snd(a, u64_t, p1_ty, zt);
                let sq = mk_fst(a, u64_t, p2_ty, r1);
                let r2 = mk_snd(a, u64_t, p2_ty, r1);
                let pv = mk_fst(a, d128, p3_ty, r2);
                let r3 = mk_snd(a, d128, p3_ty, r2);
                let pl = mk_fst(a, bs, d128, r3);
                let dg = mk_snd(a, bs, d128, r3);
                let pre = mk_disk_blk_preimage(a, ep, sq, pv, pl);
                let ok = { let __hb_22 = a.mk_eq_typed(d128, pv, zp); let __hb_23 = { let __hb_22 = a.mk_app(zh, pre); a.mk_eq_typed(d128, __hb_22, dg) }; mk_c_and(a, __hb_22, __hb_23) };
                let res_v = { let __hb_21 = { let __hb_21 = mk_pair(a, u64_t, bs, sq, pl); mk_pair(a, u64_t, p_sb, ep, __hb_21) }; mk_some(a, ver_t, __hb_21) };
                let on_some = { let __hb_20 = { let __hb_20 = mk_none(a, ver_t); mk_c_cond(a, opt_v, ok, res_v, __hb_20) }; mk_lam(a, 3, parsed_t, __hb_20) };
                { let __hb_18 = mk_verify_disk_blk(a, zh, zp, zraw); let __hb_19 = { let __hb_18 = mk_parse_disk_blk(a, zraw); let __hb_19 = mk_none(a, ver_t); mk_opt_case(a, parsed_t, opt_v, __hb_18, __hb_19, on_some) }; a.mk_eq_typed(opt_v, __hb_18, __hb_19) }
            };
            let u_v = cp.use_lemma(fr.verify_disk_blk_unfold, vu_s, vec![], vec![(0, h_ty, w_h), (1, d128, w_prev), (2, bs, raw_torn)])?;
            let (_, _, uv_rhs) = cp.arena().dest_eq(u_v.concl)?;
            let (oc2, on_some) = crate::logic::dest_app(cp.arena(), uv_rhs)?;
            let (_, on_none) = crate::logic::dest_app(cp.arena(), oc2)?;
            let oc_c = cp.arena_mut().mk_const(C_OPT_CASE, vec![parsed_t, opt_v]);
            let s1 = { let __hb_17 = &[parse_torn, cp.refl(on_none)?, cp.refl(on_some)?]; cp.app_many_eq(oc_c, __hb_17)? };
            let s2 = cp_opt_case_some(cp, na, parsed_t, opt_v, tup, on_none, on_some)?;
            let s3 = cp.beta(on_some, tup)?;
            let (_, _, s3_rhs) = cp.arena().dest_eq(s3.concl)?;
            let (ca, el) = crate::logic::dest_app(cp.arena(), s3_rhs)?;
            let (ca2, th) = crate::logic::dest_app(cp.arena(), ca)?;
            let (_, ok_tm) = crate::logic::dest_app(cp.arena(), ca2)?;

            // Refute ok_tm: its right conjunct gives w_h pre_new = d0, i.e. d1 = d0!
            let not_ok = {
                let h_ok = cp.assume(ok_tm);
                let h_dig = cp.conj_r(l, h_ok)?;
                let t3 = mk_pair(cp.arena_mut(), bs, d128, nil_b, d0);
                let t2 = mk_pair(cp.arena_mut(), d128, p3_ty, w_prev, t3);
                let t1 = mk_pair(cp.arena_mut(), u64_t, p2_ty, b0, t2);
                let pr_ep = cp.fst_pair(l, u64_t, p1_ty, b1, t1)?;
                let pr_r1 = cp.snd_pair(l, u64_t, p1_ty, b1, t1)?;
                let pr_sq = { let __hb_16 = { let __hb_16 = cp.arena_mut().mk_const(crate::logic::C_FST, vec![u64_t, p2_ty]); cp.app_eq(__hb_16, pr_r1)? }; let __hb_17 = cp.fst_pair(l, u64_t, p2_ty, b0, t2)?; cp.trans(__hb_16, __hb_17)? };
                let pr_r2 = { let __hb_14 = { let __hb_15 = cp.arena_mut().mk_const(crate::logic::C_SND, vec![u64_t, p2_ty]); cp.app_eq(__hb_15, pr_r1)? }; let __hb_15 = cp.snd_pair(l, u64_t, p2_ty, b0, t2)?; cp.trans(__hb_14, __hb_15)? };
                let pr_pv = { let __hb_12 = { let __hb_14 = cp.arena_mut().mk_const(crate::logic::C_FST, vec![d128, p3_ty]); cp.app_eq(__hb_14, pr_r2)? }; let __hb_13 = cp.fst_pair(l, d128, p3_ty, w_prev, t3)?; cp.trans(__hb_12, __hb_13)? };
                let pr_r3 = { let __hb_10 = { let __hb_13 = cp.arena_mut().mk_const(crate::logic::C_SND, vec![d128, p3_ty]); cp.app_eq(__hb_13, pr_r2)? }; let __hb_11 = cp.snd_pair(l, d128, p3_ty, w_prev, t3)?; cp.trans(__hb_10, __hb_11)? };
                let pr_pl = { let __hb_8 = { let __hb_12 = cp.arena_mut().mk_const(crate::logic::C_FST, vec![bs, d128]); cp.app_eq(__hb_12, pr_r3)? }; let __hb_9 = cp.fst_pair(l, bs, d128, nil_b, d0)?; cp.trans(__hb_8, __hb_9)? };
                let pr_dg = { let __hb_6 = { let __hb_11 = cp.arena_mut().mk_const(crate::logic::C_SND, vec![bs, d128]); cp.app_eq(__hb_11, pr_r3)? }; let __hb_7 = cp.snd_pair(l, bs, d128, nil_b, d0)?; cp.trans(__hb_6, __hb_7)? };
                let pre_eq = { let __hb_10 = cp.arena_mut().mk_const0(C_DISK_BLK_PREIMAGE); cp.app_many_eq(__hb_10, &[pr_ep, pr_sq, pr_pv, pr_pl])? };
                let h_eq = { let __hb_9 = cp.app_eq(w_h, pre_eq)?; cp.trans(__hb_9, h_pre_new)? };
                let d1_eq_d0 = { let __hb_8 = &[cp.sym(h_eq)?, h_dig, pr_dg]; cp.trans_chain(__hb_8)? };
                let d0_eq_d1 = cp.sym(d1_eq_d0)?;
                { let __hb_7 = cp.not_elim(l, d0_neq_d1, d0_eq_d1)?; cp.not_intro(l, ok_tm, __hb_7)? }
            };
            let s4 = cp_cond_of_false(cp, l, opt_v, not_ok, th, el)?;
            cp.trans_chain(&[u_v, s1, s2, s3, s4])?
        };

        // RECOVERY_LOAD_VAL = NONE -> contradicts claimed_disj (SOME w_ov ∨ SOME w_nv)!
        let rl_corrupt = cp_recovery_load_corrupt(cp, bv, fr, w_h, w_prev, cr_bug, w_dir, w_name, w_ino, torn_sec, cr_dir_eq, cr_sec_eq, ver_torn_none)?;
        let rlv_s = {
            let a = cp.arena_mut();
            let zh = a.mk_fvar(0, h_ty);
            let zp = a.mk_fvar(1, d128);
            let zd = a.mk_fvar(2, disk);
            let zdr = a.mk_fvar(3, nat);
            let zn = a.mk_fvar(4, bs);
            { let __hb_5 = mk_recovery_load_val(a, zh, zp, zd, zdr, zn); let __hb_6 = { let __hb_5 = mk_recovery_load(a, zh, zp, zd, zdr, zn); mk_fst(a, opt_v, disk, __hb_5) }; a.mk_eq_typed(opt_v, __hb_5, __hb_6) }
        };
        let actual_none = { let __hb_4 = &[
            cp.use_lemma(fr.recovery_load_val_unfold, rlv_s, vec![], vec![(0, h_ty, w_h), (1, d128, w_prev), (2, disk, cr_bug), (3, nat, w_dir), (4, bs, w_name)])?,
            { let __hb_4 = cp.arena_mut().mk_const(crate::logic::C_FST, vec![opt_v, disk]); cp.app_eq(__hb_4, rl_corrupt)? },
            { let __hb_2 = mk_none(cp.arena_mut(), ver_t); let __hb_3 = { let __hb_2 = cp.arena_mut().mk_const0(C_EV_CORRUPT); mk_disk_log_fault(cp.arena_mut(), cr_bug, __hb_2) }; cp.fst_pair(l, opt_v, disk, __hb_2, __hb_3)? },
        ]; cp.trans_chain(__hb_4)? };
        let (g1_tm, g2_tm) = {
            let a = cp.arena_mut();
            let ld = mk_recovery_load_val(a, w_h, w_prev, cr_bug, w_dir, w_name);
            ({ let __hb_3 = mk_some(a, ver_t, w_ov); a.mk_eq_typed(opt_v, ld, __hb_3) }, { let __hb_2 = mk_some(a, ver_t, w_nv); a.mk_eq_typed(opt_v, ld, __hb_2) })
        };
        let br1 = {
            let h1 = cp.assume(g1_tm);
            let neq = cp_opt_some_neq_none(cp, pc, ver_t, w_ov)?;
            { let __hb_1 = { let __hb_1 = { let __hb_1 = cp.sym(h1)?; cp.trans(__hb_1, actual_none)? }; cp.not_elim(l, neq, __hb_1)? }; cp.disch(l, g1_tm, __hb_1)? }
        };
        let br2 = {
            let h2 = cp.assume(g2_tm);
            let neq = cp_opt_some_neq_none(cp, pc, ver_t, w_nv)?;
            { let __hb_0 = { let __hb_0 = { let __hb_0 = cp.sym(h2)?; cp.trans(__hb_0, actual_none)? }; cp.not_elim(l, neq, __hb_0)? }; cp.disch(l, g2_tm, __hb_0)? }
        };
        let fls = cp.or_elim(l, claimed_disj, br1, br2)?;
        cp.not_intro(l, claim, fls)
    })
}

/// Admits the complete Stage 6 PR-60 `PosixDisk` theory (`0x3031_xxxx`) into `core`,
/// reusing an already-admitted `BvTheoryHashes`.
pub fn admit_posix_disk_theory_with_bv(
    core: &mut Core,
    bv: BvTheoryHashes,
) -> Result<PosixDiskHashes, CombError> {
    let lc = admit_list_combinators(core, &bv)?;
    let ct = admit_core_types(core, &bv, &lc)?;
    let tr = admit_transitions(core, &bv, &lc, &ct)?;
    let fr = admit_framing_and_recovery(core, &bv, &lc, &ct)?;
    let pd = admit_protocol_defs(core)?;

    let atomic_write_protocol_durable_on_ack =
        admit_atomic_write_protocol_durable_on_ack(core, &bv, &lc, &ct, &tr, &fr, &pd)?;
    let wal_append_fsync_durable_on_ack =
        admit_wal_append_fsync_durable_on_ack(core, &bv, &lc, &ct, &tr, &fr)?;
    let torn_sector_detected_fail_closed =
        admit_torn_sector_detected_fail_closed(core, &bv, &fr)?;
    let wal_chain_corrupt_detected_fail_closed =
        admit_wal_chain_corrupt_detected_fail_closed(core, &bv, &fr)?;

    let omit_parent_dir_fsync_violates_durable_on_ack =
        admit_omit_parent_dir_fsync_violates_durable_on_ack(core, &bv, &lc, &ct, &tr, &fr, &pd)?;
    let omit_file_fsync_violates_atomic_write =
        admit_omit_file_fsync_violates_atomic_write(core, &bv, &lc, &ct, &tr, &fr, &pd)?;
    let inplace_overwrite_violates_atomic_write =
        admit_inplace_overwrite_violates_atomic_write(core, &bv, &lc, &ct, &tr, &fr, &pd)?;

    Ok(PosixDiskHashes {
        bv,
        list_mem_def: lc.list_mem_def,
        list_mem_unfold: lc.list_mem_unfold,
        list_mem_nil: lc.list_mem_nil,
        list_mem_cons: lc.list_mem_cons,
        list_mem_here: lc.list_mem_here,
        list_mem_there: lc.list_mem_there,
        list_mem_append: lc.list_mem_append,
        list_filter_def: lc.list_filter_def,
        list_filter_unfold: lc.list_filter_unfold,
        list_filter_nil: lc.list_filter_nil,
        list_filter_cons: lc.list_filter_cons,
        list_filter_mem: lc.list_filter_mem,
        list_head_opt_def: lc.list_head_opt_def,
        list_head_opt_unfold: lc.list_head_opt_unfold,
        list_head_opt_nil: lc.list_head_opt_nil,
        list_head_opt_cons: lc.list_head_opt_cons,
        list_head_or_def: lc.list_head_or_def,
        list_head_or_unfold: lc.list_head_or_unfold,
        list_head_or_nil: lc.list_head_or_nil,
        list_head_or_cons: lc.list_head_or_cons,
        list_tail_def: lc.list_tail_def,
        list_tail_unfold: lc.list_tail_unfold,
        list_tail_nil: lc.list_tail_nil,
        list_tail_cons: lc.list_tail_cons,
        list_replicate_def: lc.list_replicate_def,
        list_replicate_unfold: lc.list_replicate_unfold,
        list_replicate_zero: lc.list_replicate_zero,
        list_replicate_suc: lc.list_replicate_suc,
        list_len_replicate: lc.list_len_replicate,
        list_take_def: lc.list_take_def,
        list_take_unfold: lc.list_take_unfold,
        list_take_zero: lc.list_take_zero,
        list_take_suc_cons: lc.list_take_suc_cons,
        list_take_append_len: lc.list_take_append_len,
        list_drop_def: lc.list_drop_def,
        list_drop_unfold: lc.list_drop_unfold,
        list_drop_zero: lc.list_drop_zero,
        list_drop_suc_cons: lc.list_drop_suc_cons,
        list_drop_append_len: lc.list_drop_append_len,
        list_append_assoc: lc.list_append_assoc,
        list_append_nil_r: lc.list_append_nil_r,
        list_len_append: lc.list_len_append,
        list_nth_or_def: lc.list_nth_or_def,
        list_nth_or_unfold: lc.list_nth_or_unfold,
        list_nth_or_zero_cons: lc.list_nth_or_zero_cons,
        list_nth_or_suc_cons: lc.list_nth_or_suc_cons,
        list_set_at_def: lc.list_set_at_def,
        list_set_at_unfold: lc.list_set_at_unfold,
        list_set_at_zero: lc.list_set_at_zero,
        list_set_at_suc: lc.list_set_at_suc,
        list_nth_set_at_zero: lc.list_nth_set_at_zero,
        tabulate_from_def: lc.tabulate_from_def,
        tabulate_from_unfold: lc.tabulate_from_unfold,
        tabulate_from_zero: lc.tabulate_from_zero,
        tabulate_from_suc: lc.tabulate_from_suc,
        tabulate_from_len: lc.tabulate_from_len,
        tabulate_from_ext: lc.tabulate_from_ext,
        tabulate_from_split: lc.tabulate_from_split,
        tabulate_list_nth_or: lc.tabulate_list_nth_or,
        subset_reorder_def: lc.subset_reorder_def,
        subset_reorder_unfold: lc.subset_reorder_unfold,
        collision_free_on_def: ct.collision_free_on_def,
        collision_free_on_unfold: ct.collision_free_on_unfold,
        collision_free_on_neq: ct.collision_free_on_neq,
        is_digest128_rep_def: ct.is_digest128_rep_def,
        is_digest128_rep_unfold: ct.is_digest128_rep_unfold,
        digest128_bij: ct.digest128_bij,
        digest128_len: ct.digest128_len,
        digest128_zero_def: ct.digest128_zero_def,
        sector512_rec: ct.sector512_rec,
        sector512_zero_def: ct.sector512_zero_def,
        tear_sector512_def: ct.tear_sector512_def,
        tear_sector512_unfold: ct.tear_sector512_unfold,
        sector512_to_bytes_def: ct.sector512_to_bytes_def,
        sector512_to_bytes_unfold: ct.sector512_to_bytes_unfold,
        bytes_to_sector512_def: ct.bytes_to_sector512_def,
        bytes_to_sector512_unfold: ct.bytes_to_sector512_unfold,
        sector512_roundtrip_prefix: ct.sector512_roundtrip_prefix,
        sector4k_rec: ct.sector4k_rec,
        sector4k_zero_def: ct.sector4k_zero_def,
        tear_sector4k_def: ct.tear_sector4k_def,
        tear_sector4k_unfold: ct.tear_sector4k_unfold,
        corrupt_sector_def: ct.corrupt_sector_def,
        corrupt_sector_unfold: ct.corrupt_sector_unfold,
        sector4k_to_bytes_def: ct.sector4k_to_bytes_def,
        sector4k_to_bytes_unfold: ct.sector4k_to_bytes_unfold,
        bytes_to_sector4k_def: ct.bytes_to_sector4k_def,
        bytes_to_sector4k_unfold: ct.bytes_to_sector4k_unfold,
        sector4k_roundtrip_prefix: ct.sector4k_roundtrip_prefix,
        fail_event_rec: ct.fail_event_rec,
        fd_target_rec: ct.fd_target_rec,
        fd_file_def: ct.fd_file_def,
        fd_file_unfold: ct.fd_file_unfold,
        fd_dir_def: ct.fd_dir_def,
        fd_dir_unfold: ct.fd_dir_unfold,
        fd_case_def: ct.fd_case_def,
        fd_case_unfold: ct.fd_case_unfold,
        fd_file_neq_dir: ct.fd_file_neq_dir,
        posix_disk_rec: ct.posix_disk_rec,
        crash_sched_rec: ct.crash_sched_rec,
        honest_drive_def: ct.honest_drive_def,
        honest_drive_unfold: ct.honest_drive_unfold,
        disk_op_tag_enum: ct.disk_op_tag_enum,
        inode_map_set_def: tr.inode_map_set_def,
        inode_map_set_unfold: tr.inode_map_set_unfold,
        inode_map_tear_def: tr.inode_map_tear_def,
        inode_map_tear_unfold: tr.inode_map_tear_unfold,
        apply_write_list_def: tr.apply_write_list_def,
        apply_write_list_unfold: tr.apply_write_list_unfold,
        apply_write_list_nil: tr.apply_write_list_nil,
        apply_write_list_cons: tr.apply_write_list_cons,
        apply_write_list_preserves_other: tr.apply_write_list_preserves_other,
        apply_crash_writes_def: tr.apply_crash_writes_def,
        apply_crash_writes_unfold: tr.apply_crash_writes_unfold,
        apply_crash_writes_nil: tr.apply_crash_writes_nil,
        apply_crash_writes_cons: tr.apply_crash_writes_cons,
        apply_crash_writes_preserves_other: tr.apply_crash_writes_preserves_other,
        apply_lying_corrupt_def: tr.apply_lying_corrupt_def,
        apply_lying_corrupt_unfold: tr.apply_lying_corrupt_unfold,
        apply_lying_corrupt_honest: tr.apply_lying_corrupt_honest,
        apply_dir_list_def: tr.apply_dir_list_def,
        apply_dir_list_unfold: tr.apply_dir_list_unfold,
        apply_dir_list_nil: tr.apply_dir_list_nil,
        apply_dir_list_cons: tr.apply_dir_list_cons,
        apply_dir_list_preserves_other: tr.apply_dir_list_preserves_other,
        apply_dir_list_binary_choice: tr.apply_dir_list_binary_choice,
        disk_write_sector_def: tr.disk_write_sector_def,
        disk_write_sector_unfold: tr.disk_write_sector_unfold,
        disk_fsync_file_def: tr.disk_fsync_file_def,
        disk_fsync_file_unfold: tr.disk_fsync_file_unfold,
        disk_close_fd_def: tr.disk_close_fd_def,
        disk_close_fd_unfold: tr.disk_close_fd_unfold,
        disk_rename_def: tr.disk_rename_def,
        disk_rename_unfold: tr.disk_rename_unfold,
        disk_fsync_dir_def: tr.disk_fsync_dir_def,
        disk_fsync_dir_unfold: tr.disk_fsync_dir_unfold,
        disk_log_fault_def: tr.disk_log_fault_def,
        disk_log_fault_unfold: tr.disk_log_fault_unfold,
        spontaneous_flush_rel_def: tr.spontaneous_flush_rel_def,
        spontaneous_flush_rel_unfold: tr.spontaneous_flush_rel_unfold,
        crash_step_def: tr.crash_step_def,
        crash_step_unfold: tr.crash_step_unfold,
        posix_disk_handler_def: tr.posix_disk_handler_def,
        posix_disk_handler_unfold: tr.posix_disk_handler_unfold,
        fsync_file_preserves_dirty_dirs: tr.fsync_file_preserves_dirty_dirs,
        fsync_file_preserves_durable_dir: tr.fsync_file_preserves_durable_dir,
        fsync_file_clears_inode_dirty: tr.fsync_file_clears_inode_dirty,
        fsync_dir_preserves_dirty_writes: tr.fsync_dir_preserves_dirty_writes,
        fsync_dir_preserves_durable_inodes: tr.fsync_dir_preserves_durable_inodes,
        crash_step_honest_preserves_clean_inode: tr.crash_step_honest_preserves_clean_inode,
        crash_step_honest_preserves_clean_dir: tr.crash_step_honest_preserves_clean_dir,
        tag_disk_blk_def: fr.tag_disk_blk_def,
        magic_wlog_def: fr.magic_wlog_def,
        magic_wlog_len: fr.magic_wlog_len,
        le4_to_bytes_def: fr.le4_to_bytes_def,
        le4_to_bytes_unfold: fr.le4_to_bytes_unfold,
        bytes_to_le4_def: fr.bytes_to_le4_def,
        bytes_to_le4_unfold: fr.bytes_to_le4_unfold,
        le4_bytes_roundtrip: fr.le4_bytes_roundtrip,
        le4_bytes_len: fr.le4_bytes_len,
        le8_to_bytes_def: fr.le8_to_bytes_def,
        le8_to_bytes_unfold: fr.le8_to_bytes_unfold,
        bytes_to_le8_def: fr.bytes_to_le8_def,
        bytes_to_le8_unfold: fr.bytes_to_le8_unfold,
        le8_bytes_roundtrip: fr.le8_bytes_roundtrip,
        le8_bytes_len: fr.le8_bytes_len,
        disk_blk_body_def: fr.disk_blk_body_def,
        disk_blk_body_unfold: fr.disk_blk_body_unfold,
        disk_blk_preimage_def: fr.disk_blk_preimage_def,
        disk_blk_preimage_unfold: fr.disk_blk_preimage_unfold,
        disk_blk_frame_def: fr.disk_blk_frame_def,
        disk_blk_frame_unfold: fr.disk_blk_frame_unfold,
        encode_disk_blk_def: fr.encode_disk_blk_def,
        encode_disk_blk_unfold: fr.encode_disk_blk_unfold,
        parse_disk_blk_def: fr.parse_disk_blk_def,
        parse_disk_blk_unfold: fr.parse_disk_blk_unfold,
        parse_disk_blk_frame: fr.parse_disk_blk_frame,
        parse_disk_blk_nil: fr.parse_disk_blk_nil,
        verify_disk_blk_def: fr.verify_disk_blk_def,
        verify_disk_blk_unfold: fr.verify_disk_blk_unfold,
        verify_disk_blk_encode: fr.verify_disk_blk_encode,
        verify_disk_blk_corrupt_none: fr.verify_disk_blk_corrupt_none,
        ev_missing_def: fr.ev_missing_def,
        ev_empty_def: fr.ev_empty_def,
        ev_corrupt_def: fr.ev_corrupt_def,
        ev_wal_torn_def: fr.ev_wal_torn_def,
        ev_wal_seq_def: fr.ev_wal_seq_def,
        recovery_load_def: fr.recovery_load_def,
        recovery_load_unfold: fr.recovery_load_unfold,
        recovery_load_val_def: fr.recovery_load_val_def,
        recovery_load_val_unfold: fr.recovery_load_val_unfold,
        recovery_load_disk_def: fr.recovery_load_disk_def,
        recovery_load_disk_unfold: fr.recovery_load_disk_unfold,
        wal_scan_def: fr.wal_scan_def,
        wal_scan_unfold: fr.wal_scan_unfold,
        wal_scan_nil: fr.wal_scan_nil,
        wal_scan_cons: fr.wal_scan_cons,
        wal_recover_def: fr.wal_recover_def,
        wal_recover_unfold: fr.wal_recover_unfold,
        durable_on_ack_def: pd.durable_on_ack_def,
        durable_on_ack_unfold: pd.durable_on_ack_unfold,
        atomic_write_inv_def: pd.atomic_write_inv_def,
        atomic_write_inv_unfold: pd.atomic_write_inv_unfold,
        atomic_write_d1_def: pd.atomic_write_d1_def,
        atomic_write_d1_unfold: pd.atomic_write_d1_unfold,
        atomic_write_d2_def: pd.atomic_write_d2_def,
        atomic_write_d2_unfold: pd.atomic_write_d2_unfold,
        atomic_write_d3_def: pd.atomic_write_d3_def,
        atomic_write_d3_unfold: pd.atomic_write_d3_unfold,
        atomic_write_d4_def: pd.atomic_write_d4_def,
        atomic_write_d4_unfold: pd.atomic_write_d4_unfold,
        atomic_write_d5_def: pd.atomic_write_d5_def,
        atomic_write_d5_unfold: pd.atomic_write_d5_unfold,
        buggy_omit_dir_fsync_def: pd.buggy_omit_dir_fsync_def,
        buggy_omit_dir_fsync_unfold: pd.buggy_omit_dir_fsync_unfold,
        buggy_omit_file_fsync_def: pd.buggy_omit_file_fsync_def,
        buggy_omit_file_fsync_unfold: pd.buggy_omit_file_fsync_unfold,
        buggy_inplace_write_def: pd.buggy_inplace_write_def,
        buggy_inplace_write_unfold: pd.buggy_inplace_write_unfold,
        atomic_write_protocol_durable_on_ack,
        wal_append_fsync_durable_on_ack,
        torn_sector_detected_fail_closed,
        wal_chain_corrupt_detected_fail_closed,
        omit_parent_dir_fsync_violates_durable_on_ack,
        omit_file_fsync_violates_atomic_write,
        inplace_overwrite_violates_atomic_write,
    })
}

/// Admits the complete Stage 6 PR-60 `PosixDisk` theory (`0x3031_xxxx`) into `core`.
pub fn admit_posix_disk_theory(core: &mut Core) -> Result<PosixDiskHashes, CombError> {
    let bv = crate::bv::admit_bv_theory(core)?;
    admit_posix_disk_theory_with_bv(core, bv)
}
