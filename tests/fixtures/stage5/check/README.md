# Stage 5 `PR-56` (`part check`) Test Fixtures

Fixtures in this directory are verified by `archive/compilers/wrela_self/check/tests/stage5_check_tests.rs`:
- `part_check_0x3025_expected.json`: canonical metadata fixture for `part check` (`mask = 0x00B8`, `part_id = 2`, `part_abi_version = 5`, 5 locked `CK5R` ops).
- `valid_2hole_draft.hld2`: valid 2-hole `.hld2` proof draft for `EXTRACT_GOALS` / `STITCH_PROOF` parity and `NoHoleReachesCore` negative-control testing.
- `hole0_frag.holb` / `hole1_frag.holb`: closed curried-`imp` `HOLB` v2 fragments filling `valid_2hole_draft.hld2`.
