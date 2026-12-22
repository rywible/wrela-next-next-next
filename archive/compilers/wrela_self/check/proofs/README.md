# `part check` (`0x3025_xxxx`) Proof Artifacts (`PR-56`)

Locked external-ID block: `0x3025_xxxx` (exclusive to `archive/compilers/wrela_self/check/`, `zone=archive-proofs`).

## ID Allocation Table

| External ID | Name | Role |
| --- | --- | --- |
| `0x3025_0001` | `C_CK_SPEC_MODEL` | Conservative binding to audited `0x3023_0102` (`C_PART_CHECK_SPEC`) |
| `0x3025_0002` | `C_CK_MASK_00B8` | Canonical `0x00B8` effect mask (`{CoreAdmit, CoreRegisterChecker, CoreQuery, EmitJson}`) |
| `0x3025_0003` | `C_CK_NO_HOLE_GUARD` | Conservative binding to audited `0x3023_0025` (`C_NO_HOLE_REACHES_CORE`) |
| `0x3025_0004` | `C_CK_PROV_GUARD` | Conservative binding to `0x3010_0000` (`C_PROV_HOLW`) |
| `0x3025_0005` | `C_CK_FUEL_BOUND` | Conservative binding to `0x3023_0028` (`C_MAX_CK_FUEL = 50_000_000`) |

All `.holb` proof blobs are generated deterministically by `wrela_self_check::proofs::admit_and_verify_part_check_proofs` and admitted live into `core/seed/build/holw-seed` (`used_axioms <= 0x07`, `hyps == 0`, `conditional_bridges == 0`, cold `holw-seed replay` PASS). Per repository policy, zero `.holb` or `.wchk` binary scratch files are committed outside `tests/fixtures/`.
