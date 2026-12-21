# Wrela Stage 6 native targets, `0x07` algebraic effects, and shell retirement plan (PR-60 to PR-66)

This execution plan extends Stage 5 ([wrela-stage5-self-hosted-compiler-plan.md](wrela-stage5-self-hosted-compiler-plan.md), `PR-53` to `PR-59`) into Stage 6, completing the end-state native target and effect architecture specified in [wrela-target-architecture.md](wrela-target-architecture.md).

## What changes

Stage 6 moves OS effect models and crash consistency into `0x07` (`archive/theories/`), adds minimal flat native ISA and OS/Web ABI tables under `specs/targets/` covering only the ~45 to 60 instructions emitted by the compiler, and compiles the self-hosted `WrelaCompiler` directly to standalone zero-`libc` native binaries:

1. **Pure `0x07` effect algebra and crash models (`PR-60`).** Formalizes `InteractionTree` (`step(state, reply) -> (next_state, EffectReq)`), `PosixDisk` (write reordering before sync, 512B/4KB sector tearing, unsynced parent directories after `rename`, and `v2:sha512+sha3_512` fail-closed corruption detection), `EvictableOriginStorage` for browsers, and `ConstantTimeSecrets` leakage-trace equivalence (`leak_trace(prog, pub, sec1) == leak_trace(prog, pub, sec2)`), and locks `.audit/stage6_locked_abi_spec.md` so all target backends run in parallel.
2. **Standalone native Linux `x86_64` and `arm64` binaries (`PR-61` to `PR-63`).** Adds ~45 to 60 emitted-instruction flat `isa.hol` tables (with a 1-bit `is_constant_time` column per opcode) plus raw Linux syscall tables (`syscall` `0x0F 0x05` and `svc #0` `0xD4000001`), compiles `WrelaCompiler` directly to standalone static zero-`libc` Linux ELF binaries (`stage1 == stage2`), and retires `tools/wrela_shell/` and `specs/targets/wasm/effect_launcher.c`, reaching the ~900 LOC executable TCB floor (`core/seed/` + `specs/policy/launcher.c`).
3. **macOS, Windows, browser, and WebGPU compute targets (`PR-64` to `PR-66`).** Adds flat OS ABI import maps for macOS (`libSystem.B.dylib` with `fcntl(..., F_FULLFSYNC)`) and Windows (`kernel32.dll` with `FlushFileBuffers` and `MoveFileExW`), browser dual-mode `specs/targets/web/` (`DomPatch` and ~60-line WebGPU `<canvas>` scanout + `EvictableOriginStorage` + standalone `core/seed/` `.wasm`), and deterministic WebGPU compute lowering over `DetParVm` (`specs/targets/webgpu/`), all reusing the exact same `0x07` effect and machine proofs.

## Autonomous milestone cadence and branching

Execute Stage 6 in two self-contained milestones branched from `main` after Stage 5 (`PR-59`) merges (target tables and backends may develop earlier on a prep branch against `.audit/stage6_locked_abi_spec.md` and rebase cleanly onto `main` before merging):

| Milestone | Branch name | Scope | Exit gate before merging into `main` |
| --- | --- | --- | --- |
| **Milestone 1** | `feat/stage6-m1-effects-native-linux` | `PR-60` (`archive-proofs`), `PR-61` (`specs` then `archive-proofs`), `PR-62` (`specs` then `archive-proofs`), `PR-63` (`archive-proofs`, then `specs`, then `kernel`) | `0x07` `InteractionTree`, `PosixDisk`, `EvictableOriginStorage`, and `ConstantTimeSecrets` proofs admitted in `core/seed/`; `linux_x86_64` and `linux_arm64` flat ~45 to 60 instruction `isa.hol` + `syscalls.hol` tables passing real-silicon differential conformance and crash-injection tests; standalone static zero-`libc` native `WrelaCompiler` ELF binaries passing `stage1 == stage2` on both `x86_64` and `arm64`; `tools/wrela_shell/` and `effect_launcher.c` retired; ~900 LOC executable TCB floor locked; `scripts/check-arch-gate.sh --base main --full` passes; merge into `main` via `scripts/merge-to-main.sh`. |
| **Milestone 2** | `feat/stage6-m2-darwin-windows-web-gpu` | `PR-64` (`specs` then `archive-proofs`), `PR-65` (`specs` then `archive-proofs`), `PR-66` (`specs`, then `archive-proofs`, then `kernel`) | `darwin_arm64` (`libSystem.B.dylib` + `F_FULLFSYNC`) and `windows_x86_64` (`kernel32.dll` + `FlushFileBuffers`/`MoveFileExW`) flat ABI tables + Mach-O/PE emitters passing structural/ABI validation and CI native runners; `specs/targets/web/{effects.hol,effect_launcher.mjs}` (<= 150 LOC) passing `DomPatch` XSS negative controls, WebGPU `<canvas>` scanout, `EvictableOriginStorage` audit, and client-side `core/seed/` `.wasm` verification; `specs/targets/webgpu/` passing `DetParVm` differential conformance with 0 bit divergences; `.github/workflows/release.yml` updated; `scripts/check-arch-gate.sh --base main --full` passes; merge into `main` via `scripts/merge-to-main.sh`. |

## PRs in landing order

| Phase | PR | Title | Write zone | Review-gated |
| --- | --- | --- | --- | --- |
| Q. Pure `0x07` effect algebra and crash models | `PR-60` | Formalize `0x07` `InteractionTree`, `PosixDisk` crash model, `EvictableOriginStorage`, `ConstantTimeSecrets`, and lock `stage6_locked_abi_spec.md` | `archive-proofs` | Yes |
| R. Standalone native Linux targets and shell retirement | `PR-61` | Add `linux_x86_64` ~45 to 60 instruction flat ISA + raw syscall tables, static zero-`libc` ELF backend, and `K_x86_64_eval` | Two-step (`specs` then `archive-proofs`) | Yes |
| R. Standalone native Linux targets and shell retirement | `PR-62` | Add `linux_arm64` ~45 to 60 instruction flat ISA + raw `svc #0` syscall tables, static zero-`libc` ARM64 ELF backend, and `K_arm64_eval` | Two-step (`specs` then `archive-proofs`) | Yes |
| R. Standalone native Linux targets and shell retirement | `PR-63` | Self-host `WrelaCompiler` directly to static native `x86_64`/`arm64` ELF (`stage1 == stage2`), retire `tools/wrela_shell/` and `effect_launcher.c`, and lock the ~900 LOC TCB floor | Three-step (`archive-proofs`, then `specs`, then `kernel`) | Yes |
| S. macOS, Windows, browser, and WebGPU targets | `PR-64` | Add `darwin_arm64` (`libSystem.B.dylib`, `F_FULLFSYNC`) and `windows_x86_64` (`kernel32.dll`) flat ABI tables and Mach-O/PE emitters | Two-step (`specs` then `archive-proofs`) | Yes |
| S. macOS, Windows, browser, and WebGPU targets | `PR-65` | Add `specs/targets/web/` (`DomPatch` + WebGPU `<canvas>` scanout, `EvictableOriginStorage`) and standalone client-side `core/seed/` `.wasm` verifier | Two-step (`specs` then `archive-proofs`) | Yes |
| S. macOS, Windows, browser, and WebGPU targets | `PR-66` | Add `specs/targets/webgpu/` deterministic `DetParVm` compute lowering and finalize multi-platform release workflows and gates | Three-step (`specs`, then `archive-proofs`, then `kernel`) | Yes |

## Dependency graph

```text
Stage 5 (PR-59 merged on main)
  └──► PR-60 (0x07 InteractionTree + PosixDisk + EvictableOriginStorage + ConstantTimeSecrets + stage6_locked_abi_spec.md)
         ├──► PR-61 (linux_x86_64 flat ISA/syscalls + zero-libc ELF + K_x86_64_eval)
         │      ├──► PR-63 (Native Linux x86_64/arm64 WrelaCompiler stage1==stage2 + retire tools/wrela_shell/ & effect_launcher.c)
         │      └──► PR-64 (darwin_arm64 & windows_x86_64 flat ABI tables + Mach-O/PE emitters)
         ├──► PR-62 (linux_arm64 flat ISA/syscalls + zero-libc ARM64 ELF + K_arm64_eval)
         │      ├──► PR-63
         │      └──► PR-64
         ├──► PR-65 (specs/targets/web/ DomPatch + WebGPU canvas + EvictableOriginStorage + core/seed .wasm)
         └──► PR-66 (specs/targets/webgpu/ DetParVm compute lowering + release/gate wrap-up)
```

`PR-61`, `PR-62`, `PR-65`, and `PR-66` (Steps 1 and 2) live in completely disjoint directories under `specs/targets/<target>/` and `archive/compilers/targets/<target>/` and run in parallel immediately after `PR-60` locks `.audit/stage6_locked_abi_spec.md`. `PR-64` runs in parallel with `PR-63` as soon as the `x86_64` and `arm64` `isa.hol` tables from `PR-61` and `PR-62` land. Every PR obeys Stage 4 `PR-43` disjoint write-zone isolation and zero edits to `core/seed/` logic.

### File ownership summary

| PR | Primary directories and files touched |
| --- | --- |
| `PR-60` | `archive/theories/src/{effects.rs,posix_disk.rs,origin_storage.rs,constant_time.rs}`, `tests/stage6_effects_tests.rs` |
| `PR-61` | Step 1 (`specs`): `specs/targets/linux_x86_64/{isa.hol,syscalls.hol,conformance/}`. Step 2 (`archive-proofs`): `archive/compilers/targets/linux_x86_64/`, `archive/checkers/k_x86_64_eval/`, `tests/stage6_linux_x86_64_tests.rs` |
| `PR-62` | Step 1 (`specs`): `specs/targets/linux_arm64/{isa.hol,syscalls.hol,conformance/}`. Step 2 (`archive-proofs`): `archive/compilers/targets/linux_arm64/`, `archive/checkers/k_arm64_eval/`, `tests/stage6_linux_arm64_tests.rs` |
| `PR-63` | Step 1 (`archive-proofs`): `archive/compilers/wrela_self/compose/`, `archive/cas/manifest.json`, `scripts/bootstrap-stage6.sh`, delete `tools/wrela_shell/`, `Cargo.toml` (neutral). Step 2 (`specs`): delete `specs/targets/wasm/effect_launcher.c`, update `specs/README.md`. Step 3 (`kernel`): `scripts/check-core-gate.sh`, `scripts/check-arch-gate.sh`, `.github/workflows/{ci.yml,release.yml}`, `.github/CODEOWNERS`, `AGENTS.md`, `.agents/skills/{wrela-rsi,wrela-specs}/SKILL.md`, `docs/tcb.md` |
| `PR-64` | Step 1 (`specs`): `specs/targets/darwin_arm64/abi.hol`, `specs/targets/windows_x86_64/abi.hol`, `specs/targets/{darwin_arm64,windows_x86_64}/conformance/`. Step 2 (`archive-proofs`): `archive/compilers/targets/{darwin_arm64,windows_x86_64}/`, `tests/stage6_darwin_windows_tests.rs` |
| `PR-65` | Step 1 (`specs`): `specs/targets/web/{effects.hol,effect_launcher.mjs,conformance/}`. Step 2 (`archive-proofs`): `archive/compilers/targets/web/`, `scripts/build-kseed-wasm.sh`, `tests/stage6_web_tests.rs` |
| `PR-66` | Step 1 (`specs`): `specs/targets/webgpu/{wgsl_subset.hol,dispatch.hol,conformance/}`. Step 2 (`archive-proofs`): `archive/compilers/targets/webgpu/`, `tests/stage6_webgpu_tests.rs`. Step 3 (`kernel`): `.github/workflows/release.yml`, `scripts/check-arch-gate.sh`, `docs/tcb.md` |

---

## PR-60. Formalize `0x07` `InteractionTree`, `PosixDisk` crash model, `EvictableOriginStorage`, `ConstantTimeSecrets`, and lock `stage6_locked_abi_spec.md`

- [ ] **Depends on.** Stage 5 `PR-59` merged on `main` (may draft early on a prep branch against `core/seed/` `0x07` `Bv64`/`LinMem`/`DetParVm` and rebase onto `main`).
- [ ] **Write zone.** `archive-proofs`.
- [ ] **Files.** `archive/theories/src/{effects.rs,posix_disk.rs,origin_storage.rs,constant_time.rs}`, `tests/stage6_effects_tests.rs`.
- [ ] **Change.** Build the four target-independent `0x07` effect and security theories (zero TCB, all admitted under `used_axioms <= 0x07`):
  1. `effects.rs`: pure algebraic `InteractionTree` (`step(state, reply) -> (next_state, EffectReq)`), trace equivalence, `ClosedEffects` capability restriction, and `FailClosedExternal` trace logging laws.
  2. `posix_disk.rs`: `PosixDisk = (durable_blocks, volatile_cache, dir_entries, durable_dir_entries)` modeling arbitrary write reordering before sync, 512B/4KB sector tearing on mid-write power loss, unsynced parent directories after `rename`, and fail-closed `v2:sha512+sha3_512` hash-chain corruption detection on reboot (covering HDDs, NVMe/SATA SSDs, SD/eMMC, and detecting lying-drive tearing). Prove once that `write temp -> checksum -> fsync(temp) -> rename -> fsync(parent_dir)` preserves `DurableOnAck` across all crash points.
  3. `origin_storage.rs`: `EvictableOriginStorage` browser storage model capturing origin eviction and user site-data clearing, proving that `DurableOnAck` over `EvictableOriginStorage` requires either a durable remote acknowledgment or an explicit `BrowserLocalOnly` contract override.
  4. `constant_time.rs`: `ConstantTimeSecrets` leakage-trace equivalence (`leak_trace(prog, pub, sec1) == leak_trace(prog, pub, sec2)`) parameterized by a flat ISA table's 1-bit `is_constant_time` opcode column, rejecting secret-dependent branches, memory addresses, or variable-latency instructions (`DIV`/`MOD`).
  Lock `.audit/stage6_locked_abi_spec.md` defining the flat ~45 to 60 emitted-instruction `isa.hol` schema, OS/Web ABI map schema, and `DetParVm` native lowering hooks so `PR-61`..`PR-66` run in parallel. Make zero edits to `core/` and `specs/`.
- [ ] **Result you see.** All OS crash consistency, browser eviction semantics, and cryptographic constant-time proofs live once in `0x07` and apply identically across Linux, macOS, Windows, browser, and GPU targets.
- [ ] **Unit.** Verify all theories replay in `core/seed/` under `used_axioms <= 0x07`. Add negative controls proving omitting `fsync(parent_dir)` fails `DurableOnAck` under `PosixDisk`, pretending `EvictableOriginStorage` satisfies `DurableOnAck` without remote ack or override fails, and a secret-dependent branch or lookup table fails `ConstantTimeSecrets`.
- [ ] **Live.** Run clean-slate genesis replay in `holw-seed` over all four theory modules and confirm `./scripts/check-arch-gate.sh --base HEAD~1 --fast` reports `zone=archive-proofs`.
- [ ] **Perf.** Measure `0x07` admission and replay time across all four modules. Fail if total theory replay exceeds 2 seconds on `holw-seed`.
- [ ] **Review gate.** Operator audits `PosixDisk` crash transitions, `EvictableOriginStorage` eviction rules, `ConstantTimeSecrets` leakage projection, and `.audit/stage6_locked_abi_spec.md`.

## PR-61. Add `linux_x86_64` ~45 to 60 instruction flat ISA + raw syscall tables, static zero-`libc` ELF backend, and `K_x86_64_eval`

- [ ] **Depends on.** `PR-60` (runs in parallel with `PR-62`, `PR-65`, and `PR-66`).
- [ ] **Write zone.** Two sequential single-zone PRs (`specs` first, then `archive-proofs`).
- [ ] **Files.** Step 1 (`specs`): `specs/targets/linux_x86_64/{isa.hol,syscalls.hol,conformance/}`. Step 2 (`archive-proofs`): `archive/compilers/targets/linux_x86_64/`, `archive/checkers/k_x86_64_eval/`, `tests/stage6_linux_x86_64_tests.rs`.
- [ ] **Change.** In Step 1 (`specs`), author two flat audited `DefConst` tables over `0x07` `Bv64`/`LinMem`/`PosixDisk`: (a) `isa.hol` formalizing **only the ~45 to 60 clean instructions emitted by the backend** (64-bit integer ALU, shifts, `MUL`/`DIVU`, `MOV`, `CMOV`, `CMP`/`Jcc`/`JMP`/`CALL`/`RET`, flat memory loads/stores, SIMD vector ops, `LFENCE`, and `syscall` `0x0F 0x05`, each annotated with a 1-bit `is_constant_time` flag); and (b) `syscalls.hol` mapping raw Linux `x86_64` syscall numbers (`read=0`, `write=1`, `openat=257`, `close=3`, `fsync=74`, `renameat=264`, `mmap=9`, `exit_group=231`) onto `0x07` `InteractionTree` and `PosixDisk` transitions. Ground `isa.hol` via differential execution of at least 10,000 random instruction sequences on real `x86_64` Linux silicon with zero divergences. In Step 2 (`archive-proofs`), implement the untrusted static zero-`libc` Linux `x86_64` ELF compiler backend (instruction selection, register allocation, `DetParVm` SIMD + multi-core slice lowering, `FailClosedExternal` inline boundary checks, `ConstantTimeSecrets` verifier) and prove an unconditional `ChkISA` checker `K_x86_64_eval` in `0x07` (`conditional_bridges=0`).
- [ ] **Result you see.** `.wrela` machines (`Seats`, `DurableStore`, `Universe`, `Renderer`) compile directly to standalone static zero-`libc` `x86_64` Linux ELF binaries proved end to end against `specs/targets/linux_x86_64/`.
- [ ] **Unit.** Verify 10,000/10,000 random instruction differential tests match real `x86_64` silicon with 0 divergences, verify `DurableStore` static ELF passes crash-recovery and `fsync(parent_dir)` trace tests, verify `ConstantTimeSecrets` passes on constant-time crypto primitives and rejects secret branches, and verify `K_x86_64_eval` rejects a 1-byte mutated ELF.
- [ ] **Live.** Compile and execute standalone zero-`libc` `x86_64` ELF binaries for `Seats`, `DurableStore`, and `Universe` directly on Linux (`ldd` reports `not a dynamic executable`), verify `core/seed/` genesis replay passes, and confirm `./scripts/check-arch-gate.sh --base HEAD~1 --fast` passes per single-zone commit.
- [ ] **Perf.** Measure native `x86_64` `Universe` and `DurableStore` throughput against Stage 5 Wasmtime baselines. Fail if native `x86_64` ELF is slower than Stage 5 Wasmtime on `Universe` or if `isa.hol` exceeds 600 LOC.
- [ ] **Review gate.** Operator audits `specs/targets/linux_x86_64/{isa.hol,syscalls.hol}` and the 10k real-silicon differential report.

## PR-62. Add `linux_arm64` ~45 to 60 instruction flat ISA + raw `svc #0` syscall tables, static zero-`libc` ARM64 ELF backend, and `K_arm64_eval`

- [ ] **Depends on.** `PR-60` (runs in parallel with `PR-61`, `PR-65`, and `PR-66`).
- [ ] **Write zone.** Two sequential single-zone PRs (`specs` first, then `archive-proofs`).
- [ ] **Files.** Step 1 (`specs`): `specs/targets/linux_arm64/{isa.hol,syscalls.hol,conformance/}`. Step 2 (`archive-proofs`): `archive/compilers/targets/linux_arm64/`, `archive/checkers/k_arm64_eval/`, `tests/stage6_linux_arm64_tests.rs`.
- [ ] **Change.** Mirror `PR-61` cleanly for Linux `arm64`: in Step 1 (`specs`), author flat `specs/targets/linux_arm64/isa.hol` (~45 to 60 clean fixed-width 32-bit ARM64 instructions: 64-bit ALU, `CSEL`, branches, loads/stores, NEON vector ops, `svc #0` `0xD4000001`, each with a 1-bit `is_constant_time` flag) and `syscalls.hol` (raw Linux ARM64 syscall ABI: `read=63`, `write=64`, `openat=56`, `close=57`, `fsync=82`, `renameat=38`, `mmap=222`, `exit_group=94`), grounded by 10,000 random instruction sequences on a real ARM64 Linux host (`t2a-standard-8`/`16` GCP VM within the 32-vCPU global quota) and `qemu-aarch64` with zero divergences. In Step 2 (`archive-proofs`), implement the untrusted static zero-`libc` ARM64 ELF emitter (`DetParVm` NEON + multi-core lowering, `ConstantTimeSecrets` verifier) and unconditionally proved `K_arm64_eval` on `ChkISA`.
- [ ] **Result you see.** `.wrela` machines compile directly to standalone static zero-`libc` `arm64` Linux ELF binaries with bit-identical outputs to `x86_64` and `DetWasm`.
- [ ] **Unit.** Verify 10,000/10,000 ARM64 instruction differential tests pass with 0 divergences, verify bit-identical observable outputs between `linux_x86_64`, `linux_arm64`, and `DetWasm` on `Seats`, `DurableStore`, and `Universe`, and verify `K_arm64_eval` rejects a 1-byte mutated binary.
- [ ] **Live.** Execute standalone static ARM64 ELF binaries via native ARM64 VM and `qemu-aarch64`, confirm `core/seed/` genesis replay passes, and confirm `./scripts/check-arch-gate.sh --base HEAD~1 --fast` passes per single-zone commit.
- [ ] **Perf.** Measure native ARM64 `Universe` and `DurableStore` throughput and `isa.hol` line count. Fail if `isa.hol` exceeds 550 LOC or if `K_arm64_eval` fails to beat `K_0` by at least 10x.
- [ ] **Review gate.** Operator audits `specs/targets/linux_arm64/{isa.hol,syscalls.hol}` and the 10k real-ARM64 differential report.

## PR-63. Self-host `WrelaCompiler` directly to static native `x86_64`/`arm64` ELF (`stage1 == stage2`), retire `tools/wrela_shell/` and `effect_launcher.c`, and lock the ~900 LOC TCB floor

- [ ] **Depends on.** `PR-61`, `PR-62`.
- [ ] **Write zone.** Three sequential single-zone PRs (`archive-proofs`, then `specs`, then `kernel`).
- [ ] **Files.** Step 1 (`archive-proofs`): `archive/compilers/wrela_self/compose/`, `archive/cas/manifest.json`, `scripts/bootstrap-stage6.sh`, delete `tools/wrela_shell/`, `Cargo.toml` (neutral). Step 2 (`specs`): delete `specs/targets/wasm/effect_launcher.c`, update `specs/README.md`. Step 3 (`kernel`): `scripts/check-core-gate.sh`, `scripts/check-arch-gate.sh`, `.github/workflows/{ci.yml,release.yml}`, `.github/CODEOWNERS`, `AGENTS.md`, `.agents/skills/{wrela-rsi,wrela-specs}/SKILL.md`, `docs/tcb.md`.
- [ ] **Change.** In Step 1 (`archive-proofs`), compile the unified `WrelaCompiler` (`lex_parse`, `check`, `search`, `mine`) directly through `PR-61` and `PR-62` to standalone static zero-`libc` Linux `x86_64` and `arm64` ELF binaries (`wrela`) with zero Wasmtime/V8 runtime dependency and inline verified `FailClosedExternal` checks. Add `scripts/bootstrap-stage6.sh` proving bit-identical native `stage1 == stage2` fixed-point self-hosting on both `x86_64` and `arm64`, admitting all refinement proofs in `core/seed/`, activating via `specs/policy/launcher.c`, updating `archive/cas/manifest.json`, and deleting `tools/wrela_shell/`. In Step 2 (`specs`), delete `specs/targets/wasm/effect_launcher.c` and update `specs/README.md`. In Step 3 (`kernel`), update `scripts/check-core-gate.sh`, `scripts/check-arch-gate.sh`, `.github/workflows/{ci.yml,release.yml}`, `.github/CODEOWNERS`, `AGENTS.md`, `.agents/skills/{wrela-rsi,wrela-specs}/SKILL.md`, and `docs/tcb.md` so the sole executable TCB is locked at `core/seed/` (~800 LOC logic) + `specs/policy/launcher.c` (~100 LOC) (~900 LOC total), enforcing `is_constant_time` coverage on all native `isa.hol` tables and shipping standalone zero-`libc` native `x86_64`/`arm64` `wrela` + `holw-seed` + `launcher` + durable CAS packs on GitHub Releases.
- [ ] **Result you see.** `wrela` is a standalone static native binary compiled and proved by itself with zero `libc`, zero Wasmtime/V8, zero `tools/wrela_shell/`, and zero `effect_launcher.c`, sitting above an audited ~900 LOC CompCert-verified executable TCB.
- [ ] **Unit.** Verify `scripts/bootstrap-stage6.sh` achieves bit-identical `stage1 == stage2` `v2:sha512+sha3_512` digests for both `x86_64` and `arm64` static ELF binaries, verify 1-byte tampering fails either `core/seed/` or `stage1 == stage2`, and verify `ldd` confirms zero dynamic libraries on both binaries.
- [ ] **Live.** Run the full CLI suite (`check`, `goals`, `stitch`, `compile`, `mine`, `falsify`, `diff-spec --prose`, `defaults --audit --prose`, `submit --json`, `explain --prose`, `catalog`, `cas fetch --verify-genesis`) purely via the standalone native `wrela` ELF binary, run 4-cell cold genesis replay (`scripts/verify-kseed-release.sh`), and pass `scripts/check-arch-gate.sh --base main --full`.
- [ ] **Perf.** Measure native `wrela` startup latency and `stage1 -> stage2` self-compilation time against Stage 5 Wasmtime baselines. Fail if daily CLI startup exceeds 5 ms or if native `stage1 -> stage2` self-compilation fails to beat Stage 5 Wasmtime wall time.
- [ ] **Review gate.** Operator audits the deletion of `tools/wrela_shell/` and `effect_launcher.c`, the native `stage1 == stage2` hash transcripts, and the ~900 LOC TCB inventory in `docs/tcb.md`.

## PR-64. Add `darwin_arm64` (`libSystem.B.dylib`, `F_FULLFSYNC`) and `windows_x86_64` (`kernel32.dll`) flat ABI tables and Mach-O/PE emitters

- [ ] **Depends on.** `PR-61`, `PR-62` (runs in parallel with `PR-63`, `PR-65`, and `PR-66`).
- [ ] **Write zone.** Two sequential single-zone PRs (`specs` first, then `archive-proofs`).
- [ ] **Files.** Step 1 (`specs`): `specs/targets/darwin_arm64/abi.hol`, `specs/targets/windows_x86_64/abi.hol`, `specs/targets/{darwin_arm64,windows_x86_64}/conformance/`. Step 2 (`archive-proofs`): `archive/compilers/targets/{darwin_arm64,windows_x86_64}/`, `tests/stage6_darwin_windows_tests.rs`.
- [ ] **Change.** In Step 1 (`specs`), author two flat OS ABI import tables reusing the `arm64` and `x86_64` `isa.hol` tables from `PR-61` and `PR-62` with zero re-proving of `0x07` effect or `PosixDisk` laws: (a) `specs/targets/darwin_arm64/abi.hol` mapping ~10 Mach-O `libSystem.B.dylib` symbols (`_read`, `_write`, `_open`, `_close`, `_fcntl(..., F_FULLFSYNC)` for real macOS disk flush, `_rename`, `_exit`); and (b) `specs/targets/windows_x86_64/abi.hol` mapping ~10 PE `kernel32.dll` symbols (`CreateFileW`, `ReadFile`, `WriteFile`, `CloseHandle`, `FlushFileBuffers`, `MoveFileExW` with `MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH`, `ExitProcess`). In Step 2 (`archive-proofs`), implement untrusted Mach-O (`darwin_arm64`) and PE (`windows_x86_64`) emitters proved against `isa.hol` + `abi.hol`, plus offline structural/ABI conformance validators on Linux (verifying exact Mach-O load commands, `libSystem.B.dylib` bindings, Win64 shadow space / PE import tables, and `F_FULLFSYNC` / `FlushFileBuffers` call sequences) and macOS/Windows runner jobs in `.github/workflows/release.yml` (wired in `PR-66` Step 3).
- [ ] **Result you see.** `.wrela` machines and `WrelaCompiler` cross-compile cleanly to native macOS ARM64 Mach-O and Windows x86_64 PE binaries reusing all `0x07` `PosixDisk` and effect proofs.
- [ ] **Unit.** Verify offline Mach-O and PE header, relocation, calling-convention, and import-table validators pass on emitted `Seats`, `DurableStore`, and `WrelaCompiler` binaries, and verify negative controls reject using plain `fsync` on `darwin_arm64` or omitting `MOVEFILE_WRITE_THROUGH` on `windows_x86_64`.
- [ ] **Live.** Cross-compile `Seats`, `DurableStore`, and `WrelaCompiler` for both `darwin_arm64` and `windows_x86_64` on Linux, validate emitted Mach-O/PE images structurally, verify `core/seed/` admission passes, and confirm `./scripts/check-arch-gate.sh --base HEAD~1 --fast` passes per single-zone commit.
- [ ] **Perf.** Measure cross-compile wall time and `abi.hol` line counts. Fail if either `abi.hol` exceeds 250 LOC or if Mach-O/PE emission adds more than 10% overhead over Linux ELF emission.
- [ ] **Review gate.** Operator audits `specs/targets/darwin_arm64/abi.hol` (`F_FULLFSYNC`) and `specs/targets/windows_x86_64/abi.hol` (`FlushFileBuffers` / `MoveFileExW`).

## PR-65. Add `specs/targets/web/` (`DomPatch` + WebGPU `<canvas>` scanout, `EvictableOriginStorage`) and standalone client-side `core/seed/` `.wasm` verifier

- [ ] **Depends on.** `PR-60` (runs in parallel with `PR-61`, `PR-62`, `PR-64`, and `PR-66`).
- [ ] **Write zone.** Two sequential single-zone PRs (`specs` first, then `archive-proofs`).
- [ ] **Files.** Step 1 (`specs`): `specs/targets/web/{effects.hol,effect_launcher.mjs,conformance/}`. Step 2 (`archive-proofs`): `archive/compilers/targets/web/`, `scripts/build-kseed-wasm.sh`, `tests/stage6_web_tests.rs`.
- [ ] **Change.** In Step 1 (`specs`), author `specs/targets/web/effects.hol` (flat Web API table mapping typed `DomPatch` ops `SetText`/`SetAttr`/`CreateNode`/`RemoveNode` with zero raw `innerHTML`, ~60-line WebGPU `<canvas>` scanout command submission, `Fetch`/`WebSocket` under `FailClosedExternal` + `ClosedEffects`, and OPFS `FileSystemSyncAccessHandle.flush()` / IndexedDB `durability: "strict"` honestly modeled as `EvictableOriginStorage`) paired with a dumb, zero-business-logic `specs/targets/web/effect_launcher.mjs` (<= 150 LOC total covering both `DomPatch` and `<canvas>` scanout modes). In Step 2 (`archive-proofs`), add `archive/compilers/targets/web/` lowering `.wrela` UI and canvas apps (`Seats` web demo, `Renderer` canvas demo) to `DetWasm` + `effect_launcher.mjs`, plus `scripts/build-kseed-wasm.sh` compiling zero-syscall `core/seed/` (`hol.c`, `vm.c`, `ledger.c`, `hash.c`) to a standalone client-side `.wasm` verifier so browser tabs verify proofs locally with zero server trust.
- [ ] **Result you see.** `.wrela` web apps run in browsers via either accessible typed `DomPatch` (zero XSS by construction) or direct WebGPU `<canvas>` scanout, browser storage honesty is enforced by `EvictableOriginStorage`, and `core/seed/` runs client-side in Wasm.
- [ ] **Unit.** Verify Node/headless DOM conformance tests pass for `DomPatch` (including XSS payload `<script>alert(1)</script>` rendered strictly as literal text via `SetText`), verify `EvictableOriginStorage` rejects a contract claiming `DurableOnAck` without remote ack or explicit `BrowserLocalOnly` override, verify canvas scanout command-buffer encoding matches `Renderer` expectations, and verify standalone `holw-seed.wasm` passes the full HOL-W conformance corpus in Node V8 with identical `v2:sha512+sha3_512` digests to native `holw-seed`.
- [ ] **Live.** Run `Seats` (`DomPatch` mode), `Renderer` (`<canvas>` mode), and `holw-seed.wasm` genesis replay on Node V8, and confirm `./scripts/check-arch-gate.sh --base HEAD~1 --fast` passes per single-zone commit.
- [ ] **Perf.** Measure `effect_launcher.mjs` non-blank, non-comment LOC, `holw-seed.wasm` binary size, and 1,000-patch `DomPatch` throughput. Fail if `effect_launcher.mjs` exceeds 150 LOC or if `holw-seed.wasm` exceeds 64 KiB.
- [ ] **Review gate.** Operator audits `specs/targets/web/effects.hol` and `specs/targets/web/effect_launcher.mjs`.

## PR-66. Add `specs/targets/webgpu/` deterministic `DetParVm` compute lowering and finalize multi-platform release workflows and gates

- [ ] **Depends on.** `PR-60` for Steps 1 and 2 (runs in parallel with `PR-61`, `PR-62`, `PR-64`, and `PR-65`); `PR-63`, `PR-64`, and `PR-65` for Step 3 (`kernel`).
- [ ] **Write zone.** Three sequential single-zone PRs (`specs`, then `archive-proofs`, then `kernel`).
- [ ] **Files.** Step 1 (`specs`): `specs/targets/webgpu/{wgsl_subset.hol,dispatch.hol,conformance/}`. Step 2 (`archive-proofs`): `archive/compilers/targets/webgpu/`, `tests/stage6_webgpu_tests.rs`. Step 3 (`kernel`): `.github/workflows/release.yml`, `scripts/check-arch-gate.sh`, `docs/tcb.md`.
- [ ] **Change.** In Step 1 (`specs`), author flat `specs/targets/webgpu/wgsl_subset.hol` (deterministic integer/fixed-point WGSL compute subset over `0x07` `Bv32`/`LinMem`) and `dispatch.hol` (binding `DetParVm`'s proved grid-stride bijection `i = gid; i += total_threads` with startup `device.limits` checks and Pareto workgroup selection `WG = 64, 128, 256`). In Step 2 (`archive-proofs`), implement `archive/compilers/targets/webgpu/` lowering `par_map`, `par_reduce`, `par_scan`, and `par_scatter_reduce` into verified deterministic WGSL compute shaders with zero data races, verified differentially against CPU `DetParVm` on `Universe` and `Renderer` (using headless software/GPU WebGPU runner when GPU hardware is absent). In Step 3 (`kernel`), add `specs/targets/web/effect_launcher.mjs <= 150 LOC` and native `isa.hol` `is_constant_time` checks to `scripts/check-arch-gate.sh`, update `.github/workflows/release.yml` to build and smoke-test `linux_x86_64`, `linux_arm64`, `darwin_arm64` (GitHub `macos-14` runner), `windows_x86_64` (GitHub `windows-latest` runner), and `web` (`holw-seed.wasm` + `effect_launcher.mjs`), and finalize Stage 6 documentation in `docs/tcb.md`.
- [ ] **Result you see.** `DetParVm` compiles deterministically to WebGPU compute shaders with bit-identical outputs to CPU execution, and GitHub Releases ship verified native toolchains across Linux, macOS, Windows, and Web alongside the durable CAS archive.
- [ ] **Unit.** Verify WGSL static validation (`naga` / `tint`), verify bit-identical outputs between CPU `DetParVm` and WebGPU compute across `par_map`, `par_reduce`, `par_scan`, and `par_scatter_reduce` for non-multiple work sizes (`N = 1, 63, 64, 65, 1000, 4097`) and `WG in {64, 128, 256}`, and verify `scripts/check-arch-gate.sh` rejects an oversized `effect_launcher.mjs` or an `isa.hol` entry missing `is_constant_time`.
- [ ] **Live.** Run `Universe` and `Renderer` differentially across CPU `DetParVm` and headless WebGPU compute, verify `core/seed/` genesis replay passes, and pass `scripts/check-arch-gate.sh --base main --full`.
- [ ] **Perf.** Measure `wgsl_subset.hol` + `dispatch.hol` line counts and WGSL lowering latency. Fail if either spec file exceeds 400 LOC or if WGSL emission for `Universe` exceeds 50 ms.
- [ ] **Review gate.** Operator audits `specs/targets/webgpu/{wgsl_subset.hol,dispatch.hol}`, `.github/workflows/release.yml`, and the final [tcb.md](tcb.md).

---

## Intentionally deferred scope

- **NVIDIA PTX Tensor Core backend (`specs/targets/ptx/`).** Deferred until GPU-accelerated neural/search workloads justify CUDA-specific binding tables beyond WebGPU compute.
- **CompCert AOT compilation of hot `ChkISA` checkers.** Deferred until profiling shows `vm.c` interpreter dispatch dominates checking wall time on Stage 6 workloads.
- **Enterprise UI widget libraries and OpenAPI external-adapter generators.** Untrusted Stage 6+ `archive/` catalog libraries built using the self-hosted Stage 6 compiler rather than compiler TCB features.

## What stays unproven

- Physical macOS (`darwin_arm64`) and Windows (`windows_x86_64`) runtime behavior cannot be executed on a Linux build host alone and relies on GitHub Actions `macos-14` and `windows-latest` release smoke tests plus human audit of `abi.hol`.
- Whether real hardware disks or consumer SSDs honor OS flush primitives (`fsync`, `F_FULLFSYNC`, `FlushFileBuffers`) under physical power loss remains an empirical hardware property; `0x07` proves crash safety under `PosixDisk` and fail-closed corruption detection on reboot, not physical capacitor presence.
- Speculative microarchitectural side channels (Spectre/Meltdown/power/EM) beyond `ConstantTimeSecrets` branch/memory leakage-trace equivalence and `LFENCE`/masking mitigations require verified constant-time hardware.
