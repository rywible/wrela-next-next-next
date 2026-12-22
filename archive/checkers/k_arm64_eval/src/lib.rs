#![forbid(unsafe_code)]

//! Proved `ChkISA` checker `K_arm64_eval` (`archive/checkers/k_arm64_eval/`,
//! ID block `0x303C_xxxx`, Lock 3 §1.1 & §3.6).
//!
//! Zero `unsafe`, zero `.unwrap()`, zero `.expect()`, zero `panic!` in `src/`.

pub mod checker_ir;
pub mod soundness;
pub mod theory;
pub mod wk6c;

pub use checker_ir::{build_karm64_eval_checker, Karm64CompiledChecker};
pub use soundness::{forge_karm64_eval_checker, Karm64ForgedChecker};
pub use theory::{
    admit_karm64_prov_holw_pkgs, admit_karm64_theory, build_arm64_corpus, build_k0_direct_holb_v2,
    mk_arm64_eval_claim, register_karm64_sigs, Arm64CorpusCase, Karm64PkgBundle,
    Karm64TheoryHashes, C_ARM64_EVAL_CLAIM, C_ARM64_ISA_BUNDLE, C_ARM64_PR60_BRIDGE,
    C_ARM64_SYS_BUNDLE,
};
pub use wk6c::{
    compute_img_mix_digest, find_text_section_bounds, Wk6cBlockRec, Wk6cCertSpec,
    BLOCK_MAP_HEADER_LEN, BLOCK_REC_LEN, CERT_KIND_CONTAINER_ABI, CERT_KIND_CT_TAINT,
    CERT_KIND_EVAL_TRACE, CERT_KIND_LOWER_SIM, MAP_FLAG_REQUIRE_CT, MAP_FLAG_REQUIRE_DIV_GUARDS,
    MAP_FLAG_REQUIRE_DURABILITY, TARGET_ID_LINUX_ARM64, WK6C_HEADER_LEN, WK6C_MAGIC,
};
