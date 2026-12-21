# Category-2 Target Specification: Linux `x86_64` (`specs/targets/linux_x86_64/`)

This directory defines Wrela's human-audited **Category-2 `linux_x86_64` target specification** (Stage 6 `PR-61` Step 1, locked contract `.audit/stage6_locked_abi_spec.md` §1, §2.4, §3.1–§3.6): two flat, strictly conservative `.hol` v2 `DefConst` binding tables with zero axioms, balanced `Table` trees (`AST depth <= 20 << 1024`), byte-exact `holw_sdk::v2` round-trip (`print(parse(x)) == x`), and `v2:sha512+sha3_512` canonical pins.

## Epistemic Boundary & ID Partition

- **Write zone:** Category 2 (`zone=specs`, CODEOWNERS-locked to `@rywible`, zero `specs/` -> `archive/` or `tools/` Cargo edges, zero edits to `core/`).
- **Zero axioms:** Strictly conservative `(def <ext_hex> 0 <term>)` definitions only — zero axioms, zero free variables, binder-consistent and well-typed in HOL-W over canonical reconciled `HEAD` (`9c77c90`) primitives (`0x0000_0064`, `0x3000_0002..0104`, `0x3011_0013..002F`, `0x3012_0002..0038`, `0x3013_0010..0034`) and `PR-60` shared balanced table/row constructors (`C_TBL_LEAF=0x3034_0010`, `C_TBL_NODE=0x3034_0011`, `C_SYSCALL_ROW=0x3034_0021`, `C_ISA_ROW=0x3034_0080`).
- **Exclusive ID block (`0x3035_xxxx`):**
  - `0x3035_000D..000F`: `isa.hol` local literal helpers (`BV8_OF_B8`, `BV32_OF_W32`, `NAT_OF_U16`)
  - `0x3035_0100..0139`: 58 per-row `IsaRow` definitions (`op_id = 0..57`)
  - `0x3035_0FFF`: balanced `Table` root `LINUX_X86_64_ISA_TABLE` (height 6, max combined AST depth `20`)
  - `0x3035_2000..200F`: target identity (`target_id=0x0002`, `format_id=1 ELF64`), ELF64 (`e_machine=0x3E`, `ET_EXEC=2`, base `0x400000`, `p_align=0x1000`, 3 W^X `PT_LOAD` segments, NX `PT_GNU_STACK`), SysV ABI, and CT metadata constants
  - `0x3035_100D..100F`: `syscalls.hol` local literal helpers (`BV8_OF_B8`, `BV32_OF_W32`, `NAT_OF_U16`)
  - `0x3035_1100..1113`: 20 per-row `SyscallRow` definitions (`row_id = 0..19`)
  - `0x3035_1FFF`: balanced `Table` root `LINUX_X86_64_SYSCALL_TABLE` (height 5, max combined AST depth `18`)
  - `0x3035_2100..2119`: raw Linux `x86_64` syscall ABI registers, error range (`[-4095, -1]`), `AT_FDCWD`, `SIGPIPE`/`SIG_IGN`/`sigset=8`, Linux `O_*`/`PROT_*`/`MAP_*`/`E*`, and optional `DetParVm` reference numbers (`futex=202`, `sched_yield=24`, `clone=56`)

## 1. [`isa.hol`](isa.hol) — Exact 58 Baseline `x86_64-v1` + SSE2 Instructions

Universal baseline `x86_64-v1` + SSE2 subset (zero SSE4.1/AVX/AVX-512, zero `CPUID` branches, zero `SIGILL`, zero x87/FP). Each row is `(app^7 (const 0x30340080) op_id enc_prefix enc_form_or_mask op_class role_flags sem_fn is_constant_time)`:

- **`enc_prefix : Bv32`:** `[31:24]=pfx_byte` (`0x00`/`0x48`/`0x66`/`0xF3`), `[23:16]=esc_byte` (`0x00`/`0x0F`), `[15:8]=op_byte` (base opcode for `+rd`/`cc`), `[7:0]=modrm_aux` (`/digit` or fixed ModRM byte).
- **`enc_form_or_mask : Bv32`:** `[31:24]=imm_bytes`, `[23:16]=op_width`, `[15:8]=enc_flags` (`bit8=MODRM_EXT`, `bit9=FIXED_MODRM`, `bit10=CC_NIBBLE`, `bit11=PLUS_RD`, `bit12=REX_W`, `bit13=REX_OPT`, `bit14=IMP_RAX_RDX`, `bit15=IMP_RSP`), `[7:0]=form_id`.
- **`op_class : Bv8`:** `0=Data`, `1=Alu`, `2=Shift`, `3=Cmp`, `4=Cf`, `5=Mem`, `6=Simd`, `7=Fence`, `8=Trap`, `9=Sys`.
- **`role_flags : Bv8`:** `bit0=is_mem`, `bit1=is_cond_branch`, `bit2=is_indirect_cf`, `bit3=is_varlat`, `bit4=is_syscall`, `bit5=is_trap`, `bit6=reads_flags`, `bit7=writes_flags`.
- **`is_constant_time : bool` (mandatory final field):** literal `C_BOOL_TRUE (0x00000064)` (`39` ops) or `C_BOOL_FALSE (0x30000002)` (`19` ops). Every row with `role_flags & 0x3F != 0` sets `is_constant_time = false` (Lock 3 Rule 3.2).

| `op_id` | Def ID | Mnemonic | Encoding | `op_class` | `role_flags` | `sem_fn` | `CT` |
| ---: | --- | --- | --- | ---: | :---: | :---: | :-: |
| 0 | `0x30350100` | `MOV_RR` | `48 89 /r` | `0` | `0x00` | `0x0001` | `1` |
| 1 | `0x30350101` | `MOV32_RR` | `89 /r` (zext 32->64) | `0` | `0x00` | `0x0002` | `1` |
| 2 | `0x30350102` | `MOV_RI64` | `48 B8+rd iq` | `0` | `0x00` | `0x0003` | `1` |
| 3 | `0x30350103` | `CMOVcc_RR` | `48 0F 4x /r` | `0` | `0x40` | `0x0004` | `1` |
| 4 | `0x30350104` | `LEA_RB_DISP` | `48 8D /r disp32` | `0` | `0x00` | `0x0005` | `1` |
| 5 | `0x30350105` | `LEA_RIP` | `48 8D 05/r disp32` | `0` | `0x00` | `0x0006` | `1` |
| 6 | `0x30350106` | `PUSH_R` | `50+rd` | `0` | `0x01` | `0x0007` | **`0`** |
| 7 | `0x30350107` | `POP_R` | `58+rd` | `0` | `0x01` | `0x0008` | **`0`** |
| 8 | `0x30350108` | `ADD_RR` | `48 01 /r` | `1` | `0x80` | `0x0101` | `1` |
| 9 | `0x30350109` | `ADD_RI32` | `48 81 /0 id` | `1` | `0x80` | `0x0102` | `1` |
| 10 | `0x3035010a` | `SUB_RR` | `48 29 /r` | `1` | `0x80` | `0x0103` | `1` |
| 11 | `0x3035010b` | `SUB_RI32` | `48 81 /5 id` | `1` | `0x80` | `0x0104` | `1` |
| 12 | `0x3035010c` | `IMUL_RR` | `48 0F AF /r` | `1` | `0x80` | `0x0105` | `1` |
| 13 | `0x3035010d` | `MUL_R_HI` | `48 F7 /4` | `1` | `0x80` | `0x0106` | `1` |
| 14 | `0x3035010e` | `CQO` | `48 99` | `1` | `0x00` | `0x0107` | `1` |
| 15 | `0x3035010f` | `AND_RR` | `48 21 /r` | `1` | `0x80` | `0x0108` | `1` |
| 16 | `0x30350110` | `AND_RI32` | `48 81 /4 id` | `1` | `0x80` | `0x0109` | `1` |
| 17 | `0x30350111` | `OR_RR` | `48 09 /r` | `1` | `0x80` | `0x010A` | `1` |
| 18 | `0x30350112` | `XOR_RR` | `48 31 /r` | `1` | `0x80` | `0x010B` | `1` |
| 19 | `0x30350113` | `SHL_R_CL` | `48 D3 /4` | `2` | `0x80` | `0x0201` | `1` |
| 20 | `0x30350114` | `SHL_RI8` | `48 C1 /4 ib` | `2` | `0x80` | `0x0202` | `1` |
| 21 | `0x30350115` | `SHR_R_CL` | `48 D3 /5` | `2` | `0x80` | `0x0203` | `1` |
| 22 | `0x30350116` | `SHR_RI8` | `48 C1 /5 ib` | `2` | `0x80` | `0x0204` | `1` |
| 23 | `0x30350117` | `SAR_R_CL` | `48 D3 /7` | `2` | `0x80` | `0x0205` | `1` |
| 24 | `0x30350118` | `SAR_RI8` | `48 C1 /7 ib` | `2` | `0x80` | `0x0206` | `1` |
| 25 | `0x30350119` | `ROR_RI8` | `48 C1 /1 ib` | `2` | `0x80` | `0x0207` | `1` |
| 26 | `0x3035011a` | `DIV_R` | `48 F7 /6` | `1` | `0x88` | `0x010C` | **`0`** |
| 27 | `0x3035011b` | `IDIV_R` | `48 F7 /7` | `1` | `0x88` | `0x010D` | **`0`** |
| 28 | `0x3035011c` | `CMP_RR` | `48 39 /r` | `3` | `0x80` | `0x0301` | `1` |
| 29 | `0x3035011d` | `CMP_RI32` | `48 81 /7 id` | `3` | `0x80` | `0x0302` | `1` |
| 30 | `0x3035011e` | `TEST_RR` | `48 85 /r` | `3` | `0x80` | `0x0303` | `1` |
| 31 | `0x3035011f` | `SETcc_R` | `0F 9x /0` | `3` | `0x40` | `0x0304` | `1` |
| 32 | `0x30350120` | `JMP_REL32` | `E9 cd` | `4` | `0x00` | `0x0401` | `1` |
| 33 | `0x30350121` | `CALL_REL32` | `E8 cd` | `4` | `0x00` | `0x0402` | `1` |
| 34 | `0x30350122` | `RET` | `C3` | `4` | `0x00` | `0x0403` | `1` |
| 35 | `0x30350123` | `Jcc_REL32` | `0F 8x cd` | `4` | `0x42` | `0x0404` | **`0`** |
| 36 | `0x30350124` | `CALL_R` | `FF /2` | `4` | `0x04` | `0x0405` | **`0`** |
| 37 | `0x30350125` | `JMP_R` | `FF /4` | `4` | `0x04` | `0x0406` | **`0`** |
| 38 | `0x30350126` | `LOAD_U8` | `0F B6 /r` | `5` | `0x01` | `0x0501` | **`0`** |
| 39 | `0x30350127` | `LOAD_U16` | `0F B7 /r` | `5` | `0x01` | `0x0502` | **`0`** |
| 40 | `0x30350128` | `LOAD_U32` | `8B /r` | `5` | `0x01` | `0x0503` | **`0`** |
| 41 | `0x30350129` | `LOAD_U64` | `48 8B /r` | `5` | `0x01` | `0x0504` | **`0`** |
| 42 | `0x3035012a` | `STORE_8` | `88 /r` | `5` | `0x01` | `0x0505` | **`0`** |
| 43 | `0x3035012b` | `STORE_16` | `66 89 /r` | `5` | `0x01` | `0x0506` | **`0`** |
| 44 | `0x3035012c` | `STORE_32` | `89 /r` | `5` | `0x01` | `0x0507` | **`0`** |
| 45 | `0x3035012d` | `STORE_64` | `48 89 /r` | `5` | `0x01` | `0x0508` | **`0`** |
| 46 | `0x3035012e` | `MOVDQU_LOAD` | `F3 0F 6F /r` | `6` | `0x01` | `0x0601` | **`0`** |
| 47 | `0x3035012f` | `MOVDQU_STORE` | `F3 0F 7F /r` | `6` | `0x01` | `0x0602` | **`0`** |
| 48 | `0x30350130` | `PADDD` | `66 0F FE /r` | `6` | `0x00` | `0x0603` | `1` |
| 49 | `0x30350131` | `PSUBD` | `66 0F FA /r` | `6` | `0x00` | `0x0604` | `1` |
| 50 | `0x30350132` | `PAND` | `66 0F DB /r` | `6` | `0x00` | `0x0605` | `1` |
| 51 | `0x30350133` | `POR` | `66 0F EB /r` | `6` | `0x00` | `0x0606` | `1` |
| 52 | `0x30350134` | `PXOR` | `66 0F EF /r` | `6` | `0x00` | `0x0607` | `1` |
| 53 | `0x30350135` | `PMULUDQ` | `66 0F F4 /r` | `6` | `0x00` | `0x0608` | `1` |
| 54 | `0x30350136` | `PSHUFD` | `66 0F 70 /r ib` | `6` | `0x00` | `0x0609` | `1` |
| 55 | `0x30350137` | `LFENCE` | `0F AE E8` | `7` | `0x00` | `0x0701` | `1` |
| 56 | `0x30350138` | `UD2` | `0F 0B` | `8` | `0x20` | `0x0801` | **`0`** |
| 57 | `0x30350139` | `SYSCALL` | `0F 05` | `9` | `0x10` | `0x0901` | **`0`** |

### Constant-Time Microarchitectural Caveat (Lock 3 §2.4)

- Variable-count register shifts `SHL_R_CL` (`op_id=19`), `SHR_R_CL` (`op_id=21`), and `SAR_R_CL` (`op_id=23`) — recorded in `0x3035_200D` (`0x00A8_0000`) — carry `is_constant_time = true` assuming modern fixed-latency `x86_64` cores; cryptographic code SHOULD prefer immediate shifts/rotates `SHL_RI8`, `SHR_RI8`, `SAR_RI8`, `ROR_RI8` (`0x3035_200E = 0x0350_0000`).
- Memory operations (`PUSH_R`, `POP_R`, `LOAD_U*`, `STORE_*`, `MOVDQU_*`) conservatively set `is_constant_time = false` AND `role_flags.is_mem = 1`, allowing `ct_taint_check` to permit public-address stack spills while failing closed on secret-indexed memory accesses (`sbox[secret]`).
- Self-zeroing `SUB_RR r, r` (`op_id=10`) and `XOR_RR r, r` (`op_id=18`) (`0x3035_200F = 0x0004_0400`) reset `dst_label := Public`.
- Signed 8/16/32 loads lower via `LOAD_U*` + `SHL`/`SAR`; explicit div-by-zero and `INT64_MIN / -1` guards lower via `CMP` + `Jcc_REL32 -> UD2`.
- `windows_x86_64` (`PR-64`) reuses `isa.hol` unchanged while banning `SYSCALL` (`op_id=57`).

## 2. [`syscalls.hol`](syscalls.hol) — Exact 20 Verified Raw Linux `x86_64` Syscalls

Every syscall number is verified directly against `/usr/include/x86_64-linux-gnu/asm/unistd_64.h`. Raw Linux `x86_64` syscall ABI: number in `RAX`, arguments in `(RDI, RSI, RDX, R10, R8, R9)`, kernel clobbers `RCX` and `R11`, error return predicate `ret ∈ [-4095, -1]`.

Each row is `(app^7 (const 0x30340021) row_id syscall_nr eff_tag arg_count ret_kind guard_flags posix_bind)`:

| `row_id` | Def ID | Syscall | `__NR_*` | `EffectReq` Tag | Args | `guard_flags` | Runtime / `PosixDisk` Role |
| ---: | --- | --- | ---: | :---: | ---: | :---: | --- |
| 0 | `0x30351100` | `read` | `0` | `0x02` | 3 | `0xC1` | `FsRead` (stdio + files, `EINTR` retryable) |
| 1 | `0x30351101` | `write` | `1` | `0x03` | 3 | `0xC1` | `FsWrite` (`-EPIPE` handled fail-closed) |
| 2 | `0x30351102` | `openat` | `257` | `0x01` | 4 | `0x61` | `FsOpen` (`AT_FDCWD = -100`) |
| 3 | `0x30351103` | `close` | `3` | `0x04` | 1 | `0x41` | `FsClose` (never retried on `EINTR`) |
| 4 | `0x30351104` | `fstat` | `5` | `0x06` | 2 | `0x41` | `FsStat` |
| 5 | `0x30351105` | `lseek` | `8` | `0x05` | 3 | `0x41` | `FsSeek` |
| 6 | `0x30351106` | `fsync` | `74` | `0x07` | 1 | `0xC9` | `FsFsyncFile` / `FsFsyncDir` |
| 7 | `0x30351107` | `renameat` | `264` | `0x09` | 4 | `0x71` | `FsRename` (requires subsequent `fsync(dir)`) |
| 8 | `0x30351108` | `unlinkat` | `263` | `0x0A` | 3 | `0x71` | `FsUnlink` |
| 9 | `0x30351109` | `mkdirat` | `258` | `0x0B` | 3 | `0x71` | `FsMkdir` (`cas/v2/xx/`) |
| 10 | `0x3035110a` | `getdents64` | `217` | `0x0C` | 3 | `0x41` | `FsReadDir` (`catalog sync`) |
| 11 | `0x3035110b` | `mmap` | `9` | `0x0D` | 6 | `0x41` | `MemMap` (`PROT_READ\|PROT_WRITE`, `MAP_PRIVATE\|MAP_ANONYMOUS`) |
| 12 | `0x3035110c` | `munmap` | `11` | `0x0E` | 2 | `0x41` | `MemUnmap` |
| 13 | `0x3035110d` | `pipe2` | `293` | `0x0F` | 2 | `0x41` | `ProcSpawnTcb` IPC pipe |
| 14 | `0x3035110e` | `dup3` | `292` | `0x0F` | 3 | `0x43` | `ProcSpawnTcb` (**MUST guard `oldfd != newfd`**; equal returns `-EINVAL`) |
| 15 | `0x3035110f` | `fork` | `57` | `0x0F` | 0 | `0x41` | `ProcSpawnTcb` (plain process fork; ref `__NR_clone=56` in `0x3035_2119`) |
| 16 | `0x30351110` | `execve` | `59` | `0x0F` | 3 | `0x41` | `ProcSpawnTcb` (`holw-seed` / `launcher`) |
| 17 | `0x30351111` | `wait4` | `61` | `0x0F` | 4 | `0xC1` | `ProcSpawnTcb` child reap |
| 18 | `0x30351112` | `rt_sigaction` | `13` | `0x10` | 4 | `0x45` | `_start` MUST install `SIGPIPE(13) -> SIG_IGN(1)` with `sigsetsize=8` |
| 19 | `0x30351113` | `exit_group` | `231` | `0x11` | 1 | `0x40` | `Exit` (noreturn) |

Optional `DetParVm` multi-core synchronization numbers are pinned as non-table ABI constants: `0x3035_2117` (`__NR_futex = 202`) and `0x3035_2118` (`__NR_sched_yield = 24`).

## 3. Verification Summary

- **`holw_sdk::v2`:** Both `isa.hol` (`79` lines `<= 600`, max AST depth `20`) and `syscalls.hol` (`51` lines `<= 250`, max AST depth `18`) parse cleanly, pass `v2:sha512+sha3_512` pin verification, round-trip byte-exact (`print_hol_v2_file(&parse_hol_v2(&x, true)?) == x`), and reject 1-byte body or pin tampering.
- **Silicon / Kernel Header Cross-Checks:** All `58/58` `x86_64-v1` + SSE2 instruction prefixes, escapes, opcodes, and ModRM extensions verified against GNU `as`/`objdump` on `x86_64` Linux; all `20/20` core syscalls + 3 optional/ref constants verified against `/usr/include/x86_64-linux-gnu/asm/unistd_64.h`.
- **10,000-sequence real-silicon differential conformance & `K_x86_64_eval`:** Lands in `PR-61` Step 2 (`archive-proofs`).
