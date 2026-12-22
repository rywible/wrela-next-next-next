# `part search` (`0x3026_xxxx`) Proof Artifacts

Exclusive Stage 5 Lock 2 §0.1 external-ID allocation for `archive/compilers/wrela_self/search/` (`PR-57`, `zone=archive-proofs`):

| Range | Purpose |
| --- | --- |
| `0x3026_0001..0x3026_000B` | `C_SR_RUN_PAR`, `C_SR_RUN_SEQ`, `C_SR_FUEL_USED`, `C_SR_FUEL_BUDGET`, `C_SR_PEAK_MEM`, `C_SR_EFFECTS`, `C_SR_PROPOSAL_K1..K5` |
| `0x3026_0010` | `C_SR_WITNESS` tuple satisfying `C_PART_SEARCH_SPEC` (`0x3023_0103`) |
| `0x3026_0100..0x3026_011F` | Pure `0x07` HOL-W bootstrap helpers (`Pair`, `Nat`, inductive `List`, `Cond`, `NibToNat`) |

All proofs are admitted live into `core/seed/build/holw-seed` (`SeedCore`) with `used_axioms <= 0x07`, `hyps == 0`, `conditional_bridges == 0`, and verified via cold `holw-seed replay --cas <dir>`.
