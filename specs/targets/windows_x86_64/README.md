# Category-2 Target ABI Specification: Windows x86_64 (`specs/targets/windows_x86_64/`)

This directory defines Wrela's human-audited **Category-2 Windows x86_64 (`windows_x86_64`) ABI binding table** ([`abi.hol`](abi.hol)) for Stage 6 `PR-64` Step 1. It reuses the flat x86_64-v1 + SSE2 instruction semantics in `specs/targets/linux_x86_64/isa.hol` (`0x3035_xxxx`) with **zero duplicated ISA instructions** and inherits all `0x07` `InteractionTree`, `PosixDisk`, and `ConstantTimeSecrets` proofs via `itree_handler_refines_compose`.

## Epistemic Boundary & Format Guarantees

- **Strictly conservative `DefConst` only (zero axioms):** Every form in [`abi.hol`](abi.hol) is a closed, binder-consistent, well-typed HOL-W `(def <ext_hex> <arity> <term>)` under locked block `0x3038_0000..0x3038_1FFF` built solely over canonical reconciled `HEAD` (`9c77c90`+) `0x07` primitives (`0x0000_0064`, `0x3000_0002..0x3000_012A`, `0x3011_0013..0x3011_002F`, `0x3012_0000..0x3012_0002`).
- **Balanced `Table` trees & low AST depth:** Every multi-row table uses pairwise-balanced binary `Table` trees (`WIN64_TBL_LEAF`/`WIN64_TBL_NODE`/`WIN64_TBL_EMPTY` over `List<'0>` via `C_CONS`/`C_APPEND`/`C_NIL`) and chunked byte strings (`<= 8` bytes per `C_BCONS` chain via `WIN64_BYTES_CAT`). Maximum AST depth is `22` (parser recursion depth `21`), well below both `64` and `MAX_AST_DEPTH = 1024`.
- **Canonical `.hol` v2 byte-exact round-trip & dual-family pin:** Sealed with `WRELA-V2-HOLFILE\0` `v2:sha512+sha3_512` `(pin ...)` and byte-exact under `holw_sdk::v2::print_hol_v2_file(&parse_hol_v2(&raw, true)?) == raw` (`96` lines, `<= 250` cap).
- **Zero Cargo dependencies:** Pure declarative `.hol` specification (`0` `specs/ -> archive/` Cargo edges).

## Locked ID Map (`0x3038_0000 .. 0x3038_1FFF`)

### 1. Target Metadata, Balanced `Table` Combinators & Row Constructors (`0x3038_0000 .. 0x3038_004B`)

| ID | Symbol | Value / Role |
| --- | --- | --- |
| `0x3038_0000` | `WIN64_TARGET_ID` | `0x0000_0005` (`target_id = 5`, Lock 3 §1.2) |
| `0x3038_0001` | `WIN64_FORMAT_ID` | `0x03` (`format_id = 3`, `PE32+`, Lock 3 §1.2) |
| `0x3038_0002` | `WIN64_REUSED_ISA_BLOCK` | `0x3035_0000` (reuses `linux_x86_64/isa.hol`, zero duplicated ISA rows) |
| `0x3038_0003` | `WIN64_DLL_NAME` | `"KERNEL32.dll"` (sole PE32+ IDT/ILT/IAT imported DLL) |
| `0x3038_0010..0012` | `WIN64_TBL_{LEAF,NODE,EMPTY}` | Polymorphic (arity 1) balanced `Table` constructors over `List<'0>` |
| `0x3038_0013` | `WIN64_BYTES_CAT` | `C_APPEND<Byte>` for balanced chunked byte literals |
| `0x3038_0020` | `WIN64_ABI_ROW` | `(effect_tag, symbol, arg_count, requires_utf16le, mandatory_mask, requires_mask, err_kind)` |
| `0x3038_0021` | `WIN64_FLAG_ROW` | `(flag_id, win32_numeric_value, durability_critical)` |
| `0x3038_0022` | `WIN64_BAN_ROW` | `(ban_id, banned_word, banned_symbol)` |
| `0x3038_0023` | `WIN64_PE_FIELD_ROW` | `(field_id, value, required)` |
| `0x3038_0024` | `WIN64_SEC_ROW` | `(section_name, pe_characteristics, wx_safe)` |
| `0x3038_0030` | `WIN64_MS_X64_ABI_RULES` | GP arg regs `RCX(1), RDX(2), R8(8), R9(9)` (`0x09080201`), **32-byte mandatory shadow space**, `RSP % 16 == 0` prior to `CALL`, callee-saved GP `0xF0E8` (**`RDI` & `RSI` callee-saved**, plus `RBX, RBP, R12..R15`), callee-saved `XMM6..XMM15` (`0xFFC0`), **UTF-16LE wide paths**, **100% RIP-relative** |
| `0x3038_0031` | `WIN64_PE32PLUS_HDR_SPEC` | Balanced `Table<Word32>`: `"MZ"=0x5A4D`, `e_lfanew=0x40`, `"PE\0\0"=0x4550`, `Machine=0x8664`, `TimeDateStamp=0`, `FileChars=0x22`, `Magic=0x020B`, `Subsystem=3` (`WINDOWS_CUI`), `SectionAlignment=0x1000`, `FileAlignment=0x200`, `DllCharacteristics=0x8160` (`HIGH_ENTROPY_VA\|DYNAMIC_BASE\|NX_COMPAT\|TS_AWARE`), `ImageBase=0x140000000` |
| `0x3038_0040..004B` | Monomorphic `*_LEAF`/`*_NODE` | Zero-arity specializations of `WIN64_TBL_{LEAF,NODE}` for compact balanced tables |

### 2. `KERNEL32.dll` PE32+ IAT Import Bindings (`0x3038_0100 .. 0x3038_0115`, root `0x3038_01FF`)

Covers all 17 native `EffectReq` tags (`0x01..0x11`, Lock 3 §2.1) across 20 unique `KERNEL32.dll` PE32+ IAT imports. Error conventions (`err_kind`): `0 = NoReturn`, `1 = InvalidHandleValue (-1)`, `2 = ZeroBoolFalse (0)`, `3 = NullPtr (0)`, `4 = WaitFailed (0xFFFFFFFF)`.

| ID | `EffectReq` | Import Symbol | Args | UTF-16LE `W` | Mandatory Mask | `err_kind` |
| --- | --- | --- | ---: | :-: | --- | ---: |
| `0x3038_0100` | `0x01` `FsOpen` | `CreateFileW` | 7 | **Yes** | `0x40000000` (`GENERIC_WRITE` for writable/flushable handles) | `1` |
| `0x3038_0101` | `0x02` `FsRead` | `ReadFile` | 5 | No | — | `2` |
| `0x3038_0102` | `0x03` `FsWrite` | `WriteFile` | 5 | No | — | `2` |
| `0x3038_0103` | `0x04` `FsClose` | `CloseHandle` | 1 | No | — | `2` |
| `0x3038_0104` | `0x05` `FsSeek` | `SetFilePointerEx` | 4 | No | — | `2` |
| `0x3038_0105` | `0x06` `FsStat` | `GetFileSizeEx` | 2 | No | — | `2` |
| `0x3038_0106` | `0x07` `FsFsyncFile` | `FlushFileBuffers` | 1 | No | **`0x40000000` (`GENERIC_WRITE` required)** | `2` |
| `0x3038_0107` | `0x08` `FsFsyncDir` | `MoveFileExW` | 3 | **Yes** | **`0x00000009` (`REPLACE_EXISTING \| WRITE_THROUGH`)** | `2` |
| `0x3038_0108` | `0x09` `FsRename` | `MoveFileExW` | 3 | **Yes** | **`0x00000009` (`REPLACE_EXISTING \| WRITE_THROUGH`)** | `2` |
| `0x3038_0109` | `0x0A` `FsUnlink` | `DeleteFileW` | 1 | **Yes** | — | `2` |
| `0x3038_010A` | `0x0B` `FsMkdir` | `CreateDirectoryW` | 2 | **Yes** | — | `2` |
| `0x3038_010B` | `0x0C` `FsReadDir` | `FindFirstFileW` | 2 | **Yes** | — | `1` |
| `0x3038_010C` | `0x0C` `FsReadDir` | `FindNextFileW` | 2 | No | — | `2` |
| `0x3038_010D` | `0x0C` `FsReadDir` | `FindClose` | 1 | No | — | `2` |
| `0x3038_010E` | `0x02` stdio | `GetStdHandle` | 1 | No | — | `1` |
| `0x3038_010F` | `0x0D` `MemMap` | `VirtualAlloc` | 4 | No | **`0x00003000` (`MEM_COMMIT \| MEM_RESERVE`)** | `3` |
| `0x3038_0110` | `0x0E` `MemUnmap` | `VirtualFree` | 3 | No | **`0x00008000` (`MEM_RELEASE`)** | `2` |
| `0x3038_0111` | `0x0F` `ProcSpawnTcb` | `CreateProcessW` | 10 | **Yes** | — | `2` |
| `0x3038_0112` | `0x0F` `ProcSpawnTcb` | `WaitForSingleObject` | 2 | No | — | `4` |
| `0x3038_0113` | `0x0F` `ProcSpawnTcb` | `GetExitCodeProcess` | 2 | No | — | `2` |
| `0x3038_0114` | `0x10` `LogFault` | `WriteFile` | 5 | No | — | `2` |
| `0x3038_0115` | `0x11` `Exit` | `ExitProcess` | 1 | No | — | `0` |

> **Win64 Calling Convention & Durability Rules:**
> - First 4 integer/pointer arguments pass in `RCX`, `RDX`, `R8`, `R9`; arguments `5..10` (e.g., `ReadFile`, `WriteFile`, `CreateFileW`, `CreateProcessW`) pass on the stack immediately above the **mandatory 32-byte shadow space** (`[RSP+0x20]`, `[RSP+0x28]`, ...) with `RSP % 16 == 0` prior to `CALL`.
> - **`RDI` and `RSI` are callee-saved** (along with `RBX`, `RBP`, `R12..R15`, and `XMM6..XMM15`) — distinct from SysV Linux x86_64!
> - `FlushFileBuffers` requires the file handle to have been opened via `CreateFileW` with **`GENERIC_WRITE` (`0x40000000`)**.
> - Atomic replacement + directory durability refines `FsRename` (`0x09`) + `FsFsyncDir` (`0x08`) via `MoveFileExW` with mandatory `dwFlags = 0x09` (`MOVEFILE_REPLACE_EXISTING (0x01) | MOVEFILE_WRITE_THROUGH (0x08)`).

### 3. Win32 Flags, PE32+ Container, W^X Sections & Explicit Bans (`0x3038_0200 .. 0x3038_1FFF`)

- **Win32 Numeric Flags (`0x3038_0200..0214`, root `0x3038_02FF`):** `GENERIC_READ (0x80000000)`, **`GENERIC_WRITE (0x40000000)`**, `FILE_SHARE_READ (0x1)`, `CREATE_ALWAYS (0x2)`, `OPEN_EXISTING (0x3)`, `FILE_ATTRIBUTE_NORMAL (0x80)`, **`MOVEFILE_REPLACE_EXISTING (0x1)`**, **`MOVEFILE_WRITE_THROUGH (0x8)`**, **`MOVEFILE_ATOMIC_FLAGS (0x9)`**, `STD_{INPUT,OUTPUT,ERROR}_HANDLE (-10/-11/-12)`, `MEM_COMMIT (0x1000)`, `MEM_RESERVE (0x2000)`, `MEM_RELEASE (0x8000)`, `PAGE_READONLY (0x2)`, `PAGE_READWRITE (0x4)`, `PAGE_EXECUTE_READ (0x20)`, `INFINITE (0xFFFFFFFF)`, `INVALID_HANDLE_VALUE (-1)`.
- **PE32+ Header Fields (`0x3038_1000..100B`, root `0x3038_10FF`):** 64B DOS stub (`e_lfanew = 0x40`), `"PE\0\0"`, `Machine = 0x8664`, `TimeDateStamp = 0`, `Magic = 0x020B`, `Subsystem = WINDOWS_CUI (3)`, `SectionAlignment = 0x1000`, `FileAlignment = 0x200`, `DllCharacteristics = 0x8160`, `ImageBase = 0x140000000` (100% RIP-relative code/data, zero absolute 64-bit relocations).
- **3 W^X PE32+ Sections (`0x3038_1100..1102`, root `0x3038_11FF`):** `.text` (`0x60000020` `RX`), `.rdata` (`0x40000040` `R`, single-DLL `KERNEL32.dll` IDT/ILT/IAT), `.data` (`0xC0000040` `RW`).
- **Hard Bans (`0x3038_1200..1203`, root `0x3038_12FF`):**
  1. Raw `SYSCALL` (`0x0F 0x05`) — banned; all OS calls go through `KERNEL32.dll` PE32+ IAT.
  2. `MoveFileExW` omitting `MOVEFILE_WRITE_THROUGH (0x08)` — banned (negative control in `PR-64` Step 2 MUST reject missing `0x08`).
  3. ANSI `*A` path APIs (`CreateFileA`, etc.) — banned; all path/process APIs MUST use UTF-16LE `*W` symbols.
  4. `FlushFileBuffers` on a handle lacking `GENERIC_WRITE (0x40000000)` — banned.
- **Top-level Bundle (`0x3038_1FFF`, `WINDOWS_X86_64_ABI_SPEC`):** Balanced tuple tying together all metadata, Win64 calling-convention rules, PE32+ header, and all 5 balanced tables.

## Verification Tiers & Honest Boundaries

- **Tier D (Linux build host):** `abi.hol` parsed, byte-exact round-tripped, 1-byte body/pin tamper-tested, closedness/type/depth verified via `holw_sdk::v2`; `PR-64` Step 2 adds offline PE32+ structural/ABI/durability validators and missing-`MOVEFILE_WRITE_THROUGH`/`SYSCALL` negative controls.
- **Tier C (CI `windows-latest` runner, `PR-66` Step 3):** Native `llvm-objdump -p` IAT inspection and `Seats`/`DurableStore` (`FlushFileBuffers` + `MoveFileExW(0x09)`) execution smoke tests.
- **Stays unproven:** Physical Windows storage controller capacitor honesty under sudden power loss remains an empirical hardware property outside software proof.
