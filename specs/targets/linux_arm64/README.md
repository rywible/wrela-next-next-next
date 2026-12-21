# Category-2 Target Specification: Linux ARM64 (`specs/targets/linux_arm64/`)

This directory defines Wrela's human-audited **Category-2 Linux ARM64 (`linux_arm64`, `target_id = 0x0003`) specification** for Stage 6 `PR-62` Step 1: two flat, strictly conservative `.hol` v2 `DefConst` tables binding the exact **58** compiler-emitted baseline ARMv8.0-A + NEON instructions and **20** raw Linux AArch64 `svc #0` syscalls onto Wrela's target-independent `0x07` mathematical and effect libraries (`Bv8`, `Bv32`, `Bv64`, `Bv128`, `LinMem`, `InteractionTree`, `PosixDisk`, `ConstantTimeSecrets`).

## Epistemic Boundary & Format Guarantees

- **Zero axioms, conservative `DefConst` only:** Every form in [`isa.hol`](isa.hol) and [`syscalls.hol`](syscalls.hol) is a closed, binder-consistent, well-typed HOL-W `(def <ext_hex> 0 <term>)` under locked block `0x3036_xxxx`, sealed with a `v2:sha512+sha3_512` canonical content `(pin <256hex>)` under `WRELA-V2-HOLFILE\0`.
- **Byte-exact `.hol` v2 round-trip:** Both files contain pure canonical S-expressions (no inline `;` comments) so `holw_sdk::v2::print_hol_v2_file(&holw_sdk::v2::parse_hol_v2(&src, true)?) == src` holds literally byte-for-byte.
- **Balanced `Table` roots (`MAX_AST_DEPTH = 1024`):** Each row is an independent `(def ...)` and the table roots (`0x3036_0fff`, `0x3036_1fff`) are pairwise-balanced binary trees built bottom-up with `C_TBL_LEAF` (`0x3034_0010`) and `C_TBL_NODE` (`0x3034_0011`), keeping max AST depth at `34` (`isa.hol`) and `21` (`syscalls.hol`) (`<= 64 << 1024`) and all `C_BCONS` strings `<= 31` bytes (`<= 64`).
- **Zero Cargo edges:** Referencing `0x07` and `0x3034_xxxx` HOL-W constant IDs inside declarative `.hol` tables introduces zero `specs/ -> archive/` or `specs/ -> tools/` Cargo dependencies.

## ID Map (`0x3036_xxxx`, Disjoint from `0x3010..0x302F` & Other `0x3030..0x303F` Blocks)

| Sub-range | File | Contents |
| --- | --- | --- |
| `0x3036_0001..0x3036_0003` | [`isa.hol`](isa.hol) | Local conservative literal constructors (`ARM64_NAT_OF_U16`, `ARM64_BV8_OF_NIBS`, `ARM64_BV32_OF_NIBS`) built over reconciled `0x3011..0x3013` primitives |
| `0x3036_0100..0x3036_0139` | [`isa.hol`](isa.hol) | Exact **58** `IsaRow` (`0x3034_0080`) instruction rows (`op_id = 0..57`) |
| `0x3036_0fff` | [`isa.hol`](isa.hol) | `ARM64_ISA_TABLE` — pairwise-balanced `Table` root over all 58 `IsaRow`s |
| `0x3036_2000..0x3036_2024` | [`isa.hol`](isa.hol) | Target/register/condition/ELF64 constants, global `x18` reserve, non-trapping `UDIV`/`SDIV` + `CBZ`/`BRK` trap-guard spec, and `ConstantTimeSecrets` caveat |
| `0x3036_1001..0x3036_1003` | [`syscalls.hol`](syscalls.hol) | Local conservative literal constructors (`ARM64_SYS_NAT_OF_U16`, `ARM64_SYS_BV8_OF_NIBS`, `ARM64_SYS_BV32_OF_NIBS`) |
| `0x3036_1100..0x3036_1113` | [`syscalls.hol`](syscalls.hol) | Exact **20** `SyscallRow` (`0x3034_0021`) raw Linux AArch64 `svc #0` rows (`row_id = 0..19`) |
| `0x3036_1fff` | [`syscalls.hol`](syscalls.hol) | `LINUX_ARM64_SYSCALL_TABLE` — pairwise-balanced `Table` root over all 20 `SyscallRow`s |
| `0x3036_2100..0x3036_2114` | [`syscalls.hol`](syscalls.hol) | Linux AArch64 `svc #0` ABI constants (`X8`, `X0..X5`, `[-4095,-1]`, `AT_FDCWD`, AArch64 `O_DIRECTORY=0x4000`, `SIGPIPE`/`SIG_IGN`, `SIGCHLD`, `dup3` guard) |

External reconciled primitives referenced (zero collisions with `HEAD` `9c77c90`):
- Core HOL-W & containers: `C_BOOL_TRUE` (`0x0000_0064`), `C_BOOL_FALSE` (`0x3000_0002`), `TY_PAIR`/`C_PAIR_MK` (`0x3000_0022`/`0x3000_0025`), `TY_NAT` (`0x3000_0104`), `TY_LIST` (`0x3000_0123`).
- Nibbles, bytes, nat-byte, and bitvectors: `C_NIB_0..15` (`0x3011_0020..0x3011_002F`), `C_BNIL`/`C_BCONS`/`C_B8` (`0x3012_0000..0x3012_0002`), `C_NAT_ADD`/`C_NAT_MUL`/`C_BYTE_TO_NAT`/`C_POW2_8`/`C_POW2_16` (`0x3012_0012..0x3012_0037`), `TY_BV8`/`C_BV8_OF_NAT` (`0x3013_0010`/`0x3013_0014`), `TY_BV32`/`C_BV32_OF_NAT` (`0x3013_0030`/`0x3013_0034`).
- Stage 6 shared constructors (`PR-60`, `0x3034_xxxx`): `C_TBL_LEAF` (`0x3034_0010`), `C_TBL_NODE` (`0x3034_0011`), `C_TBL_EMPTY` (`0x3034_0012`), `C_SYSCALL_ROW` (`0x3034_0021`), `C_ISA_ROW` (`0x3034_0080`).

## 1. [`isa.hol`](isa.hol) — Exact 58 Baseline ARMv8.0-A + NEON Instructions

### Architectural, Security & ABI Invariants Encoded in `0x3036_20xx`

- **Global `x18` reservation (`0x3036_2005 = 18`, `0x3036_200A = 0x1FFB_FFFF`):** Register `x18` is globally reserved out of the allocatable GP register mask (`x0..x28` excluding `x18`; `x29=FP`, `x30=LR`, `x31=SP/XZR`, 16-byte SP alignment `0x3036_2009 = 16`, callee-saved `x19..x28` mask `0x3036_200B = 0x1FF8_0000`) so `darwin_arm64` (`PR-64`) reuses `isa.hol` and register allocation unchanged.
- **True ARM64 `UDIV`/`SDIV` non-trapping semantics + `CBZ`/`BRK` trap modeling (`0x3036_2010..0x3036_2013`):** ARM64 hardware `UDIV_64` and `SDIV_64` never trap (`x / 0 = 0`, `INT64_MIN / -1 = INT64_MIN`). `ARM64_UDIV_TRAPS_ON_ZERO`, `ARM64_SDIV_TRAPS_ON_ZERO`, and `ARM64_SDIV_TRAPS_ON_MIN_NEG1` are all `false`, and `ARM64_DIV_TRAP_GUARD_SPEC` (`0x3036_2013`) binds `(UDIV=25, SDIV=26, CBZ=31, SUBS=11, B_COND=30, BRK=56)` so the `PR-62` compiler and `K_arm64_eval` emit and verify explicit `CBZ -> BRK` (div-by-zero) and `INT64_MIN / -1 -> BRK` guards for bit-identical trap parity with `linux_x86_64` and `DetWasm`.
- **`ConstantTimeSecrets` & Rule 3.2 `is_constant_time` + `role_flags`:**
  - `role_flags` bits: `bit0=0x01` (`is_mem`), `bit1=0x02` (`is_cond_branch`), `bit2=0x04` (`is_indirect_cf`), `bit3=0x08` (`is_varlat`), `bit4=0x10` (`is_syscall`), `bit5=0x20` (`is_trap`), `bit6=0x40` (`reads_flags`), `bit7=0x80` (`writes_flags`).
  - Every `IsaRow` terminates with a literal `C_BOOL_TRUE` (`0x0000_0064`) or `C_BOOL_FALSE` (`0x3000_0002`). All **20** rows with `(role_flags & 0x3F) != 0` carry `is_constant_time = false` (12 memory ops where addresses must be `Public` while stored/loaded values may be `Secret` for stack spills, 2 conditional branches `B_COND`/`CBZ_64`, 2 indirect CF ops `BLR`/`BR`, 2 variable-latency dividers `UDIV_64`/`SDIV_64`, 1 trap `BRK`, 1 syscall `SVC_0`). The remaining **38** rows carry `is_constant_time = true` (`RET` fixes `Rn = X30` with mask `0xFFFF_FFFF` so it cannot be abused as indirect CF; `EOR x, x, x` and `SUB x, x, x` reset taint to `Public`).
  - **Microarchitectural caveat (`0x3036_2014 = true`, `0x3036_2015`):** Variable-count shifts/rotates (`LSLV_64`, `LSRV_64`, `ASRV_64`, `RORV_64`) are marked `is_constant_time = true` assuming modern fixed-latency ARMv8.0-A cores; cryptographic code SHOULD prefer immediate shifts/rotates (`UBFM_64`, `SBFM_64`).
- **Static ELF64 framing (`0x3036_2020..0x3036_2023`):** `EM_AARCH64 = 0x00B7`, fixed base `0x0040_0000`, **64 KiB page alignment `p_align = 0x0001_0000`** (compatible with both 4 KiB and 64 KiB ARM64 Linux kernels), 3 W^X `PT_LOAD` segments + NX `PT_GNU_STACK`.

### Complete 58-Row `IsaRow` Table (`op_id` `0..57`, `ext_id = 0x3036_0100 + op_id`)

All 58 `(match, mask)` patterns satisfy `(match & mask) == match`, are 100% pairwise disjoint (1,653/1,653 pairs), and are verified against `/usr/bin/aarch64-linux-gnu-as -march=armv8-a`. `op_class`: `0=Data, 1=Alu, 2=Shift, 3=Cmp, 4=Cf, 5=Mem, 6=Simd, 7=Fence, 8=Trap, 9=Sys`.

| `op_id` | `ext_id` | Mnemonic | Match (`Bv32`) | Mask (`Bv32`) | Class | `role_flags` | `sem_fn` | `CT` |
| ---: | --- | --- | --- | --- | ---: | :---: | :---: | :-: |
| 0 | `0x30360100` | `MOVZ_64` | `0xD2800000` | `0xFF800000` | 0 | `0x00` | `0x0101` | `1` |
| 1 | `0x30360101` | `MOVK_64` | `0xF2800000` | `0xFF800000` | 0 | `0x00` | `0x0102` | `1` |
| 2 | `0x30360102` | `ORR_REG_64` (`MOV` via `XZR`) | `0xAA000000` | `0xFFE0FC00` | 0 | `0x00` | `0x0103` | `1` |
| 3 | `0x30360103` | `ADR` | `0x10000000` | `0x9F000000` | 0 | `0x00` | `0x0104` | `1` |
| 4 | `0x30360104` | `ADRP` | `0x90000000` | `0x9F000000` | 0 | `0x00` | `0x0105` | `1` |
| 5 | `0x30360105` | `CSEL_64` | `0x9A800000` | `0xFFE00C00` | 0 | `0x40` | `0x0106` | `1` |
| 6 | `0x30360106` | `CSINC_64` (`CSET`) | `0x9A800400` | `0xFFE00C00` | 0 | `0x40` | `0x0107` | `1` |
| 7 | `0x30360107` | `ADD_REG_64` | `0x8B000000` | `0xFFE0FC00` | 1 | `0x00` | `0x0201` | `1` |
| 8 | `0x30360108` | `ADD_IMM_64` | `0x91000000` | `0xFF800000` | 1 | `0x00` | `0x0202` | `1` |
| 9 | `0x30360109` | `SUB_REG_64` | `0xCB000000` | `0xFFE0FC00` | 1 | `0x00` | `0x0203` | `1` |
| 10 | `0x3036010a` | `SUB_IMM_64` | `0xD1000000` | `0xFF800000` | 1 | `0x00` | `0x0204` | `1` |
| 11 | `0x3036010b` | `SUBS_REG_64` (`CMP`) | `0xEB000000` | `0xFFE0FC00` | 3 | `0x80` | `0x0205` | `1` |
| 12 | `0x3036010c` | `SUBS_IMM_64` (`CMP` imm) | `0xF1000000` | `0xFF800000` | 3 | `0x80` | `0x0206` | `1` |
| 13 | `0x3036010d` | `MUL_64` | `0x9B007C00` | `0xFFE0FC00` | 1 | `0x00` | `0x0207` | `1` |
| 14 | `0x3036010e` | `UMULH_64` | `0x9BC07C00` | `0xFFE0FC00` | 1 | `0x00` | `0x0208` | `1` |
| 15 | `0x3036010f` | `MSUB_64` (`rem = a - q*b`) | `0x9B008000` | `0xFFE08000` | 1 | `0x00` | `0x0209` | `1` |
| 16 | `0x30360110` | `AND_REG_64` | `0x8A000000` | `0xFFE0FC00` | 1 | `0x00` | `0x020A` | `1` |
| 17 | `0x30360111` | `ANDS_REG_64` (`TST`) | `0xEA000000` | `0xFFE0FC00` | 3 | `0x80` | `0x020B` | `1` |
| 18 | `0x30360112` | `EOR_REG_64` | `0xCA000000` | `0xFFE0FC00` | 1 | `0x00` | `0x020C` | `1` |
| 19 | `0x30360113` | `LSLV_64` | `0x9AC02000` | `0xFFE0FC00` | 2 | `0x00` | `0x0301` | `1` |
| 20 | `0x30360114` | `LSRV_64` | `0x9AC02400` | `0xFFE0FC00` | 2 | `0x00` | `0x0302` | `1` |
| 21 | `0x30360115` | `ASRV_64` | `0x9AC02800` | `0xFFE0FC00` | 2 | `0x00` | `0x0303` | `1` |
| 22 | `0x30360116` | `RORV_64` | `0x9AC02C00` | `0xFFE0FC00` | 2 | `0x00` | `0x0304` | `1` |
| 23 | `0x30360117` | `UBFM_64` | `0xD3400000` | `0xFFC00000` | 2 | `0x00` | `0x0305` | `1` |
| 24 | `0x30360118` | `SBFM_64` | `0x93400000` | `0xFFC00000` | 2 | `0x00` | `0x0306` | `1` |
| 25 | `0x30360119` | `UDIV_64` (non-trapping) | `0x9AC00800` | `0xFFE0FC00` | 1 | `0x08` | `0x020D` | **`0`** |
| 26 | `0x3036011a` | `SDIV_64` (non-trapping) | `0x9AC00C00` | `0xFFE0FC00` | 1 | `0x08` | `0x020E` | **`0`** |
| 27 | `0x3036011b` | `B` | `0x14000000` | `0xFC000000` | 4 | `0x00` | `0x0401` | `1` |
| 28 | `0x3036011c` | `BL` | `0x94000000` | `0xFC000000` | 4 | `0x00` | `0x0402` | `1` |
| 29 | `0x3036011d` | `RET` (`X30` fixed) | `0xD65F03C0` | `0xFFFFFFFF` | 4 | `0x00` | `0x0403` | `1` |
| 30 | `0x3036011e` | `B_COND` | `0x54000000` | `0xFF000010` | 4 | `0x42` | `0x0404` | **`0`** |
| 31 | `0x3036011f` | `CBZ_64` | `0xB4000000` | `0xFF000000` | 4 | `0x02` | `0x0405` | **`0`** |
| 32 | `0x30360120` | `BLR` (Darwin stub) | `0xD63F0000` | `0xFFFFFC1F` | 4 | `0x04` | `0x0406` | **`0`** |
| 33 | `0x30360121` | `BR` | `0xD61F0000` | `0xFFFFFC1F` | 4 | `0x04` | `0x0407` | **`0`** |
| 34 | `0x30360122` | `LDRB_UIMM` | `0x39400000` | `0xFFC00000` | 5 | `0x01` | `0x0501` | **`0`** |
| 35 | `0x30360123` | `LDRH_UIMM` | `0x79400000` | `0xFFC00000` | 5 | `0x01` | `0x0502` | **`0`** |
| 36 | `0x30360124` | `LDR_W_UIMM` | `0xB9400000` | `0xFFC00000` | 5 | `0x01` | `0x0503` | **`0`** |
| 37 | `0x30360125` | `LDR_X_UIMM` | `0xF9400000` | `0xFFC00000` | 5 | `0x01` | `0x0504` | **`0`** |
| 38 | `0x30360126` | `STRB_UIMM` | `0x39000000` | `0xFFC00000` | 5 | `0x01` | `0x0505` | **`0`** |
| 39 | `0x30360127` | `STRH_UIMM` | `0x79000000` | `0xFFC00000` | 5 | `0x01` | `0x0506` | **`0`** |
| 40 | `0x30360128` | `STR_W_UIMM` | `0xB9000000` | `0xFFC00000` | 5 | `0x01` | `0x0507` | **`0`** |
| 41 | `0x30360129` | `STR_X_UIMM` | `0xF9000000` | `0xFFC00000` | 5 | `0x01` | `0x0508` | **`0`** |
| 42 | `0x3036012a` | `STP_X_PRE` (16B SP save) | `0xA9800000` | `0xFFC00000` | 5 | `0x01` | `0x0509` | **`0`** |
| 43 | `0x3036012b` | `LDP_X_POST` (16B SP restore) | `0xA8C00000` | `0xFFC00000` | 5 | `0x01` | `0x050A` | **`0`** |
| 44 | `0x3036012c` | `LDR_Q_UIMM` (NEON 128b) | `0x3DC00000` | `0xFFC00000` | 6 | `0x01` | `0x0601` | **`0`** |
| 45 | `0x3036012d` | `STR_Q_UIMM` (NEON 128b) | `0x3D800000` | `0xFFC00000` | 6 | `0x01` | `0x0602` | **`0`** |
| 46 | `0x3036012e` | `ADD_4S` | `0x4EA08400` | `0xFFE0FC00` | 6 | `0x00` | `0x0603` | `1` |
| 47 | `0x3036012f` | `SUB_4S` | `0x6EA08400` | `0xFFE0FC00` | 6 | `0x00` | `0x0604` | `1` |
| 48 | `0x30360130` | `MUL_4S` | `0x4EA09C00` | `0xFFE0FC00` | 6 | `0x00` | `0x0605` | `1` |
| 49 | `0x30360131` | `AND_16B` | `0x4E201C00` | `0xFFE0FC00` | 6 | `0x00` | `0x0606` | `1` |
| 50 | `0x30360132` | `ORR_16B` | `0x4EA01C00` | `0xFFE0FC00` | 6 | `0x00` | `0x0607` | `1` |
| 51 | `0x30360133` | `EOR_16B` | `0x6E201C00` | `0xFFE0FC00` | 6 | `0x00` | `0x0608` | `1` |
| 52 | `0x30360134` | `DUP_4S_GP` | `0x4E040C00` | `0xFFFFFC00` | 6 | `0x00` | `0x0609` | `1` |
| 53 | `0x30360135` | `UMOV_W_LANE` (`S[0..3]`) | `0x0E043C00` | `0xFFE7FC00` | 6 | `0x00` | `0x060A` | `1` |
| 54 | `0x30360136` | `DSB_ISH` | `0xD5033B9F` | `0xFFFFFFFF` | 7 | `0x00` | `0x0701` | `1` |
| 55 | `0x30360137` | `CSDB` | `0xD503229F` | `0xFFFFFFFF` | 7 | `0x00` | `0x0702` | `1` |
| 56 | `0x30360138` | `BRK` | `0xD4200000` | `0xFFE0001F` | 8 | `0x20` | `0x0703` | **`0`** |
| 57 | `0x30360139` | `SVC_0` (banned on Darwin) | `0xD4000001` | `0xFFFFFFFF` | 9 | `0x10` | `0x0704` | **`0`** |

## 2. [`syscalls.hol`](syscalls.hol) — Exact 20 Linux AArch64 `svc #0` Syscalls

Calling convention (`0x3036_2100..0x3036_2114`): syscall number in `X8`, up to 6 arguments in `X0..X5`, return value in `X0` (kernel error iff `ret ∈ [-4095, -1]`), invoked via `svc #0` (`0xD400_0001`). Every syscall number is verified directly against `/usr/include/asm-generic/unistd.h` (included by `/usr/aarch64-linux-gnu/include/asm/unistd.h` with `__ARCH_WANT_RENAMEAT` and `__ARCH_WANT_NEW_STAT`). AArch64-specific `O_DIRECTORY = 040000` (`0x4000`, distinct from x86_64's `0x10000`) is verified against `/usr/aarch64-linux-gnu/include/asm/fcntl.h`.

| `row_id` | `ext_id` | Syscall | `X8` nr | `EffectReq` tag | Args | `abi_flags` | Runtime Contract |
| ---: | --- | --- | ---: | :---: | ---: | :---: | --- |
| 0 | `0x30361100` | `read` | `63` | `0x02` (`FsRead`) | 3 | `0x01` | `fd ∈ {0,1,2}` covers stdio |
| 1 | `0x30361101` | `write` | `64` | `0x03` (`FsWrite`) | 3 | `0x01` | Returns `-EPIPE` on dead child pipe once `SIGPIPE=SIG_IGN` |
| 2 | `0x30361102` | `openat` | `56` | `0x01` (`FsOpen`) | 4 | `0x05` | `AT_FDCWD=-100`, ARM64 `O_DIRECTORY=0x4000` |
| 3 | `0x30361103` | `close` | `57` | `0x04` (`FsClose`) | 1 | `0x01` | Standard fd close |
| 4 | `0x30361104` | `fstat` | `80` | `0x06` (`FsStat`) | 2 | `0x01` | `__NR3264_fstat` |
| 5 | `0x30361105` | `lseek` | `62` | `0x05` (`FsSeek`) | 3 | `0x01` | `__NR3264_lseek` |
| 6 | `0x30361106` | `fsync` | `82` | `0x07` (`FsFsyncFile`) | 1 | `0x09` | Also serves `0x08` (`FsFsyncDir`) per `fd_table` (`0x3036_2110`) |
| 7 | `0x30361107` | `renameat` | `38` | `0x09` (`FsRename`) | 4 | `0x05` | Atomic rename; requires parent-dir `fsync` for `DurableOnAck` |
| 8 | `0x30361108` | `unlinkat` | `35` | `0x0A` (`FsUnlink`) | 3 | `0x05` | `AT_FDCWD=-100` |
| 9 | `0x30361109` | `mkdirat` | `34` | `0x0B` (`FsMkdir`) | 3 | `0x05` | `cas/v2/xx/` creation |
| 10 | `0x3036110a` | `getdents64` | `61` | `0x0C` (`FsReadDir`) | 3 | `0x01` | Directory listing (`catalog sync`) |
| 11 | `0x3036110b` | `mmap` | `222` | `0x0D` (`MemMap`) | 6 | `0x01` | `__NR3264_mmap`, `PROT_RW=0x3`, `MAP_PRIVATE\|MAP_ANON=0x22` |
| 12 | `0x3036110c` | `munmap` | `215` | `0x0E` (`MemUnmap`) | 2 | `0x01` | Release mapped arena |
| 13 | `0x3036110d` | `pipe2` | `59` | `0x0F` (`ProcSpawnTcb`) | 2 | `0x01` | IPC pipes to `holw-seed` / `launcher` |
| 14 | `0x3036110e` | `dup3` | `24` | `0x0F` (`ProcSpawnTcb`) | 3 | `0x11` | **MUST guard `oldfd != newfd`** before `dup3` (else `-EINVAL`) |
| 15 | `0x3036110f` | `clone` | `220` | `0x0F` (`ProcSpawnTcb`) | 5 | `0x41` | Plain `SIGCHLD=17`, zero `CLONE_VM` stack hazard |
| 16 | `0x30361110` | `execve` | `221` | `0x0F` (`ProcSpawnTcb`) | 3 | `0x01` | Exec `holw-seed` / `launcher` |
| 17 | `0x30361111` | `wait4` | `260` | `0x0F` (`ProcSpawnTcb`) | 4 | `0x01` | Reap child status |
| 18 | `0x30361112` | `rt_sigaction` | `134` | `0x10` (`LogFault`) | 4 | `0x21` | `_start` MUST install `SIGPIPE(13) -> SIG_IGN(1)` (`sigsetsize=8`) before IPC |
| 19 | `0x30361113` | `exit_group` | `94` | `0x11` (`Exit`) | 1 | `0x02` | Process termination (noreturn) |

*(Optional multi-core `DetParVm` syscalls `futex=98` and `sched_yield=124` remain outside the 20-entry core table; single-thread execution is bit-identical.)*

## Verification Summary

- `specs/targets/linux_arm64/isa.hol`: **87** lines (`<= 550`), 86 conservative `DefConst`s, max AST depth **34** (`<= 64 << 1024`), byte-exact `holw_sdk::v2` round-trip, `v2:sha512+sha3_512` pin verified (`53302d02...26076d7`), 1-byte tamper rejected, 58/58 instructions uniquely matched against `aarch64-linux-gnu-as -march=armv8-a`.
- `specs/targets/linux_arm64/syscalls.hol`: **46** lines (`<= 250`), 45 conservative `DefConst`s, max AST depth **21** (`<= 64 << 1024`), byte-exact `holw_sdk::v2` round-trip, `v2:sha512+sha3_512` pin verified (`9875dc53...45d61f53`), 1-byte tamper rejected, 20/20 syscall numbers cross-checked against `/usr/include/asm-generic/unistd.h`.
