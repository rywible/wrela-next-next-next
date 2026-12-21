# Category-2 Target Specification: WebAssembly (`DetWasm`) (`specs/targets/wasm/`)

This directory defines Wrela's human-audited **Category-2 WebAssembly (`DetWasm`) specification**: three flat, strictly conservative `.hol` v2 `DefConst` tables binding W3C WebAssembly binary decoding, static validation, and per-opcode execution onto the shared `0x07` mathematical library (`Bv32`, `Bv64`, `Bv128`, `LinMem`, `VmState`), backed by the official W3C `.wast` conformance suite and a 4-engine 10,000-module differential fuzzer.

## Epistemic Boundary & Stage 4 Architecture

- **Zero axioms (`0x07` conservative `DefConst` only):** Every entry in `decode.hol`, `validate.hol`, and `exec_wasm_op.hol` is a closed, binder-consistent, well-typed HOL-W `(def <ext_hex> 0 <term>)` in `.hol` v2 S-expression format (`m2_locked_abi_spec.md` §5.6) sealed with a `v2:sha512+sha3_512` canonical content `(pin <256hex>)`.
- **Target-agnostic `0x07` math vs. flat W3C target bindings:** Fixed-width bitvectors (`0x3013_xxxx`), total linear memory (`0x3014_xxxx`), core containers (`0x3016_xxxx`), and abstract VM combinators (`0x3017_xxxx`) live in untrusted `archive/theories/`. This directory supplies only the flat W3C wire, validation, and opcode-dispatch bindings under locked block `0x3019_xxxx`, ready for direct consumption by `PR-49`'s compositional `K_wasm_eval` proof builder.
- **External execution boundary:** Production deployments executing certified `.wasm` modules on Wasmtime, Node/V8, or browser runtimes opt into this directory plus the thin host effect launcher (added in `PR-50b`). Out-of-loop multi-silicon calibration (`archive/policy/calibration/`) stays outside soundness.

## `.hol` v2 Table Schema & ID Map (`0x3019_xxxx`)

All three files use exact `.hol` v2 S-expressions (`'k`, `bool`, `ind`, `(fun A B)`, `(T <ext_hex> A*)`; `(bvar i A)`, `(fvar id A)`, `(const <ext_hex> A*)`, `(app t u)`, `(lam A t)`), zero free variables, and byte-exact canonical AST round-trip.

Every `DetWasm` opcode (236 total: 110 core single-byte opcodes, 2 `0xFC` bulk-memory opcodes, and 124 deterministic `0xFD` `v128` integer SIMD opcodes) has a 1-to-1 addressable `DefConst` across all three tables using the uniform slot formula:

| Opcode family | `op_id` | `decode.hol` ID | `validate.hol` ID | `exec_wasm_op.hol` ID |
| --- | --- | --- | --- | --- |
| Core (`0x00 .. 0xC4`) | `byte` | `0x3019_0100 + byte` | `0x3019_1100 + byte` | `0x3019_2100 + byte` |
| Bulk memory (`0xFC sub`) | `0x0100 + sub` | `0x3019_0200 + sub` | `0x3019_1200 + sub` | `0x3019_2200 + sub` |
| Deterministic `v128` SIMD (`0xFD sub`) | `0x0200 + sub` | `0x3019_0300 + sub` | `0x3019_1300 + sub` | `0x3019_2300 + sub` |

### 1. [`decode.hol`](decode.hol) (`0x3019_0000 .. 0x3019_0FFF`)

- `0x30190000` (`WASM_MAGIC_VERSION`): exact 8-byte W3C v1 binary header `\0asm\x01\x00\x00\x00` encoded via locked `C_BCONS`/`C_B8`/`C_NIB_*`.
- `0x30190001` (`WASM_SECTION_ORDER_TABLE`): W3C section IDs `0..13` with `(sec_id, allowed_in_detwasm, w3c_order_rank)` — custom (`0`) repeatable; strict monotonic rank `1 < 3 < 4 < 5 < 6 < 7 < 8 < 9 < 12 (DataCount) < 10 (Code) < 11 (Data)`; Import (`2`) and Tag (`13`) rejected.
- `0x30190002..0x30190005` (`WASM_LEB128_{U32,S32,S33,S64}_RULE`): exact byte-length caps, bit widths, signedness, and final-byte overflow/sign-extension masks.
- `0x30190010..0x3019001d` (`IMM_*`): 14 structured immediate-shape descriptors (`NONE`, `BLOCKTYPE`, `U32`, `S32`, `S64`, `MEMARG`, `BR_TABLE`, `CALL_INDIRECT`, `V128_CONST`, `LANEIDX`, `SHUFFLE16`, `VALTYPE_VEC`, `ZERO_BYTE`, `TWO_ZERO_BYTES`).
- `0x30190020` (`DEC_ROW`) and `0x30190FFF` (`DECODE_WASM_OPCODE_TABLE`): flat list of all 236 `(prefix_byte, wire_opcode, detwasm_op_id, imm_kind, imm_param)` rows (with `imm_param` carrying natural `max_align_log2` for `MEMARG` and exact lane count for SIMD lane/shuffle ops).

### 2. [`validate.hol`](validate.hol) (`0x3019_1000 .. 0x3019_1FFF`)

- `0x30191010` (`VALIDATE_ALLOWED_VALTYPES`): `[0x7f (i32), 0x7e (i64), 0x7b (v128)]`.
- `0x30191011` (`VALIDATE_FORBIDDEN_VALTYPES`): rejects floats (`f32`/`f64`), reference types (`funcref` as value, `externref`, `ref`, `ref_null`), GC types, and `exnref`.
- `0x30191012` (`VALIDATE_DETERMINISM_GATE`): 32 explicit range-rejection rules enforcing the strict `DetWasm` determinism gate across all 7 banned feature classes:
  1. Scalar & vector floats (`f32`, `f64`, `f32x4`, `f64x2`, saturating float truncations)
  2. Relaxed SIMD (`0xFD 0x100..0x113`)
  3. Threads / atomics (`0xFE`, shared memory limits `0x02`/`0x03`)
  4. Imports (section `2`)
  5. Exceptions (section `13`, `try`/`catch`/`throw`/`rethrow`/`delegate`/`try_table`)
  6. GC (`0xFB` prefix, GC heap/value type tags)
  7. Reference types (`ref.null`/`is_null`/`func`/`as_non_null`, `call_ref`, `table.get`/`set`/`grow`/`copy`/`fill`/`init`)
- `0x30191013` (`VALIDATE_MODULE_LIMITS`): single memory (`max_pages = 2^16 = 65536`), single funcref table (`max_elems = 16384`), control depth (`1024`), locals (`65535`), multi-value results (`16`), `memory64 = 0`.
- `0x30191020` (`VAL_ROW`) and `0x30191FFF` (`VALIDATE_WASM_OP_TABLE`): flat list of all 236 `(op_id, pop_types, push_types, req_flag_mask, ctrl_rule_tag)` entries driving W3C Appendix A polymorphic stack-typing and bounds checks.

### 3. [`exec_wasm_op.hol`](exec_wasm_op.hol) (`0x3019_2000 .. 0x3019_2FFF`)

- `0x30192000` (`EXEC_TRAP_TABLE`): binds exact W3C trap classes onto `0x3017_0010..0x3017_0018` (`Unreachable`, `DivByZero`, `IntOverflow`, `OobMemory`, `OutOfFuel`, `IndirectCallMismatch`, `BadBranch`, `CallStackExhausted`, `UndefTableElem`).
- `0x30192001` (`EXEC_SHIFT_MASKS`): exact W3C shift/rotate masks (`i32 = 31`, `i64 = 63`, `i8x16 = 7`, `i16x8 = 15`, `i32x4 = 31`, `i64x2 = 63`).
- `0x30192002` (`EXEC_MEM_CONFIG`): 64 KiB page size, 65,536-page Wasm32 max, exact 64-bit unsigned `addr + offset` overflow checking, `-1` (`0xffffffff`) on failed `memory.grow`, 256 call-depth bound.
- `0x30192020` (`EXEC_ROW`) and `0x30192FFF` (`EXEC_WASM_OP_TABLE`): flat list of all 236 `(op_id, lifted_0x07_math_op, shift_mask_or_width, trap_mask, sem_tag)` rows binding every opcode onto its `0x3013_xxxx` (`Bv32`/`Bv64`/`Bv128`), `0x3014_xxxx` (`LinMem`), or `0x3017_xxxx` (`VmState`) primitive with exact trap guards (`INT32_MIN / -1`, `INT64_MIN / -1`, `/ 0`, `% 0`, OOB memory).

### External `0x07` ID Block Alignment (`m2_locked_abi_spec.md` §3.5 & `archive/theories/`)

- `0x0000_0064`, `0x3000_0002..0x3000_0127`, `0x3003_0040`: canonical `True`/`False`, `Pair`/`PairMk`, `Nat`/`Zero`/`Suc`, `List`/`Nil`/`Cons`, `Option` (`holw_sdk::proof`, `logic.rs`, `nat_list.rs`, `godel_switch.rs`)
- `0x3011_0013`, `0x3011_0020..0x3011_002F`: `C_W32`, `C_NIB_0..C_NIB_15` (`chkvm.rs`, `prov_holw_v2.rs`)
- `0x3012_0000..0x3012_0036`: `C_BNIL`, `C_BCONS`, `C_B8`, `C_NAT_ADD`, `C_NAT_MUL`, `C_BYTE_TO_NAT`, `C_POW2_8` (`prov_holw_v2.rs`; `Nib`/`Byte`/`Bytes`/`Word32` are compound `Pair`/`List` aliases)
- `0x3013_0010..0x3013_007E` + `0x3013_0100..0x3013_03CF`: canonical `Bv8`/`Bv32`/`Bv64`/`Bv128` types and ops (`bv.rs`) plus disjoint extended Wasm/SIMD ops
- `0x3014_0001..0x3014_0018` + `0x3014_0110..0x3014_0133`: canonical `LinMem` type and `load_u32_le`/`load_u64_le`/`store_u32_le`/`store_u64_le`/`grow_bounded` (`linmem.rs`) plus disjoint Wasm narrow/bulk/v128 memory adapters
- `0x3016_0010..0x3016_0031`: `Sum`/`Result` and fixpoint proof combinators (`proof_combinators.rs`)
- `0x3017_0010..0x3017_0071` + `0x3017_0100..0x3017_0103`: `Trap` constructors, control primitives, typed `VmOpSem` lifts, and `VmState`/`Val`/`Trap`/`Outcome` types (strictly disjoint from `abstract_vm.rs` `0x3017_0001..0x3017_0006`)

## Conformance & 4-Engine Differential Verification (`conformance/`)

- [`conformance/hol_v2.py`](conformance/hol_v2.py): strict `.hol` v2 S-expression parser, canonical §4.3 encoder, `v2:sha512+sha3_512` pin verifier, HOL-W closure/binder/type checker.
- [`conformance/hol_engine.py`](conformance/hol_engine.py): **Engine 1** — table-driven decoder, static validator, and interpreter driven strictly from the parsed ASTs of `decode.hol`, `validate.hol`, and `exec_wasm_op.hol` (comments ignored).
- [`conformance/run_conformance.py`](conformance/run_conformance.py): runs pin-tamper checks, live `.hol` table mutation checks, all 12 determinism-gate rejection checks, and the official W3C `.wast` suite (51 core integer, memory, control, and deterministic `v128` SIMD `.wast` files) from `$WASM_SPEC_DIR/test/core`, with automatic fallback to [`conformance/fixtures/detwasm_offline.wast`](conformance/fixtures/detwasm_offline.wast).
- [`conformance/diff_fuzz.py`](conformance/diff_fuzz.py): generates 10,000+ deterministic valid `DetWasm` binaries across 8 randomized archetypes (including trap edge cases) and executes every single module across **all 4 real engines** (`specs/targets/wasm/*.hol`, W3C OCaml `wasm`, `wasmtime`, and Node V8), asserting 0 divergences plus a live negative-control mutation catch across all 3 external engines.

### Running Locally

```bash
# Official W3C .wast conformance suite (defaults to /home/ryanwible/.cache/wrela-tools/wasm-spec/test/core)
python3 specs/targets/wasm/conformance/run_conformance.py

# Pinned offline DetWasm fixture bundle (requires only wat2wasm/wast2json)
python3 specs/targets/wasm/conformance/run_conformance.py --offline

# 4-engine 10,000-module differential fuzzing + negative-control self-check
python3 specs/targets/wasm/conformance/diff_fuzz.py --count 10000 --seed 20261220
```
