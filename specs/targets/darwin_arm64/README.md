# Category-2 Target ABI Specification: Darwin ARM64 (`specs/targets/darwin_arm64/`)

This directory defines Wrela's human-audited **Category-2 macOS Apple Silicon (`darwin_arm64`) ABI binding table** ([`abi.hol`](abi.hol)) for Stage 6 `PR-64` Step 1. It reuses the flat ARMv8.0-A + NEON instruction semantics in `specs/targets/linux_arm64/isa.hol` (`0x3036_xxxx`) with **zero duplicated ISA instructions** and inherits all `0x07` `InteractionTree`, `PosixDisk`, and `ConstantTimeSecrets` proofs via `itree_handler_refines_compose`.

## Epistemic Boundary & Format Guarantees

- **Strictly conservative `DefConst` only (zero axioms):** Every form in [`abi.hol`](abi.hol) is a closed, binder-consistent, well-typed HOL-W `(def <ext_hex> <arity> <term>)` under locked block `0x3037_0000..0x3037_1FFF` built solely over canonical reconciled `HEAD` (`9c77c90`+) `0x07` primitives (`0x0000_0064`, `0x3000_0002..0x3000_012A`, `0x3011_0013..0x3011_002F`, `0x3012_0000..0x3012_0002`).
- **Balanced `Table` trees & low AST depth:** Every multi-row table uses pairwise-balanced binary `Table` trees (`DARWIN_TBL_LEAF`/`DARWIN_TBL_NODE`/`DARWIN_TBL_EMPTY` over `List<'0>` via `C_CONS`/`C_APPEND`/`C_NIL`) and chunked byte strings (`<= 8` bytes per `C_BCONS` chain via `DARWIN_BYTES_CAT`). Maximum AST depth is `20` (parser recursion depth `19`), well below both `64` and `MAX_AST_DEPTH = 1024`.
- **Canonical `.hol` v2 byte-exact round-trip & dual-family pin:** Sealed with `WRELA-V2-HOLFILE\0` `v2:sha512+sha3_512` `(pin ...)` and byte-exact under `holw_sdk::v2::print_hol_v2_file(&parse_hol_v2(&raw, true)?) == raw` (`89` lines, `<= 250` cap).
- **Zero Cargo dependencies:** Pure declarative `.hol` specification (`0` `specs/ -> archive/` Cargo edges).

## Locked ID Map (`0x3037_0000 .. 0x3037_1FFF`)

### 1. Target Metadata, Balanced `Table` Combinators & Row Constructors (`0x3037_0000 .. 0x3037_004B`)

| ID | Symbol | Value / Role |
| --- | --- | --- |
| `0x3037_0000` | `DARWIN_TARGET_ID` | `0x0000_0004` (`target_id = 4`, Lock 3 §1.2) |
| `0x3037_0001` | `DARWIN_FORMAT_ID` | `0x02` (`format_id = 2`, `MachO64`, Lock 3 §1.2) |
| `0x3037_0002` | `DARWIN_REUSED_ISA_BLOCK` | `0x3036_0000` (reuses `linux_arm64/isa.hol`, zero duplicated ISA rows) |
| `0x3037_0003` | `DARWIN_DYLIB_PATH` | `"/usr/lib/libSystem.B.dylib"` (sole linked dynamic library) |
| `0x3037_0004` | `DARWIN_DYLINKER_PATH` | `"/usr/lib/dyld"` (`LC_LOAD_DYLINKER`) |
| `0x3037_0010..0012` | `DARWIN_TBL_{LEAF,NODE,EMPTY}` | Polymorphic (arity 1) balanced `Table` constructors over `List<'0>` |
| `0x3037_0013` | `DARWIN_BYTES_CAT` | `C_APPEND<Byte>` for balanced chunked byte literals |
| `0x3037_0020` | `DARWIN_ABI_ROW` | `(effect_tag, symbol, fixed_args, has_variadic, mandatory_arg1, requires_arg1, err_kind)` |
| `0x3037_0021` | `DARWIN_FLAG_ROW` | `(flag_id, darwin_numeric_value, distinct_from_linux)` |
| `0x3037_0022` | `DARWIN_BAN_ROW` | `(ban_id, banned_word, banned_symbol)` |
| `0x3037_0023` | `DARWIN_MACHO_CMD_ROW` | `(lc_cmd, required, param)` |
| `0x3037_0024` | `DARWIN_SEG_ROW` | `(seg_name, initprot, maxprot, align_bytes, seg_flags)` |
| `0x3037_0030` | `DARWIN_AAPCS64_ABI_RULES` | `SP` 16B aligned, `X0..X7` GP args (`0xFF`), `X19..X29` callee-saved (`0x3FF80000`), `V8..V15` callee-saved (`0xFF00`), **`X18` (`18`) platform-reserved**, **`variadic_on_stack = true`**, 128B red zone |
| `0x3037_0031` | `DARWIN_MACHO_HDR_SPEC` | Balanced `Table<Word32>`: `MH_MAGIC_64=0xFEEDFACF`, `CPU_TYPE_ARM64=0x0100000C`, `CPU_SUBTYPE_ARM64_ALL=0`, `MH_EXECUTE=2`, `MH_FLAGS=0x00200085` (`NOUNDEFS\|DYLDLINK\|TWOLEVEL\|PIE`), `align=0x4000` (16 KiB), `__PAGEZERO=4096` MiB (4 GiB), `CS_ADHOC\|CS_LINKER_SIGNED=0x00020002`, `CSMAGIC_EMBEDDED_SIGNATURE=0xFADE0CC0`, `CSMAGIC_CODEDIRECTORY=0xFADE0C02`, `CS_HASHTYPE_SHA256=2`, `macos 14.0=0x000E0000` |
| `0x3037_0040..004B` | Monomorphic `*_LEAF`/`*_NODE` | Zero-arity specializations of `DARWIN_TBL_{LEAF,NODE}` for compact balanced tables |

### 2. `libSystem.B.dylib` Symbol Bindings (`0x3037_0100 .. 0x3037_0111`, root `0x3037_01FF`)

Covers all 17 native `EffectReq` tags (`0x01..0x11`, Lock 3 §2.1) across the 16 unique `libSystem.B.dylib` external symbols. Error conventions (`err_kind`): `0 = NoReturn`, `1 = NegOneErrno` (`-1`), `2 = MapFailed` (`(void*)-1`), `3 = DirectErrno` (`0` or positive `errno`).

| ID | `EffectReq` | Symbol | Fixed Args | Variadic on Stack | Mandatory `arg1` | `err_kind` |
| --- | --- | --- | ---: | :-: | --- | ---: |
| `0x3037_0100` | `0x01` `FsOpen` | `_open` | 2 | **Yes** (`mode`) | — | `1` |
| `0x3037_0101` | `0x02` `FsRead` | `_read` | 3 | No | — | `1` |
| `0x3037_0102` | `0x03` `FsWrite` | `_write` | 3 | No | — | `1` |
| `0x3037_0103` | `0x04` `FsClose` | `_close` | 1 | No | — | `1` |
| `0x3037_0104` | `0x05` `FsSeek` | `_lseek` | 3 | No | — | `1` |
| `0x3037_0105` | `0x06` `FsStat` | `_fstat` | 2 | No | — | `1` |
| `0x3037_0106` | `0x07` `FsFsyncFile` | `_fcntl` | 2 | **Yes** (`0`) | **`51` (`F_FULLFSYNC`)** | `1` |
| `0x3037_0107` | `0x08` `FsFsyncDir` | `_fcntl` | 2 | **Yes** (`0`) | **`51` (`F_FULLFSYNC`)** | `1` |
| `0x3037_0108` | `0x09` `FsRename` | `_rename` | 2 | No | — | `1` |
| `0x3037_0109` | `0x0A` `FsUnlink` | `_unlink` | 1 | No | — | `1` |
| `0x3037_010A` | `0x0B` `FsMkdir` | `_mkdir` | 2 | No | — | `1` |
| `0x3037_010B` | `0x0C` `FsReadDir` | `_getdirentries64` | 4 | No | — | `1` |
| `0x3037_010C` | `0x0D` `MemMap` | `_mmap` | 6 | No | — | `2` |
| `0x3037_010D` | `0x0E` `MemUnmap` | `_munmap` | 2 | No | — | `1` |
| `0x3037_010E` | `0x0F` `ProcSpawnTcb` | `_posix_spawn` | 6 | No | — | `3` |
| `0x3037_010F` | `0x0F` `ProcSpawnTcb` | `_waitpid` | 3 | No | — | `1` |
| `0x3037_0110` | `0x10` `LogFault` | `_write` | 3 | No | — | `1` |
| `0x3037_0111` | `0x11` `Exit` | `_exit` | 1 | No | — | `0` |

> **Apple Silicon AAPCS64 Divergence:** Unnamed variadic arguments (`mode` on `_open`, third arg `0` on `_fcntl`) **MUST** be passed on the stack (8-byte aligned slots at `[SP + 0]`), never in `X2`.

### 3. Darwin Numeric OS Flags (`0x3037_0200 .. 0x3037_0211`, root `0x3037_02FF`)

Critical flags marked `distinct_from_linux = true` differ numerically from Linux `x86_64`/`arm64` headers and MUST never reuse Linux constants:

- `O_RDONLY = 0x0000`, `O_WRONLY = 0x0001`, `O_RDWR = 0x0002`
- **`O_APPEND = 0x0008`** (Linux `0x0400`), **`O_CREAT = 0x0200`** (Linux `0x0040`), **`O_TRUNC = 0x0400`** (Linux `0x0200`), **`O_EXCL = 0x0800`** (Linux `0x0080`), **`O_DIRECTORY = 0x00100000`** (Linux arm64 `0x4000`), **`O_CLOEXEC = 0x01000000`** (Linux `0x080000`)
- **`F_FULLFSYNC = 51` (`0x00000033`)** — mandatory real media barrier flush for both `FsFsyncFile` and `FsFsyncDir`
- `PROT_NONE = 0x0`, `PROT_READ = 0x1`, `PROT_WRITE = 0x2`, `PROT_EXEC = 0x4`, `MAP_PRIVATE = 0x0002`, **`MAP_ANON = 0x1000`** (Linux `MAP_ANONYMOUS = 0x0020`), `SEEK_SET = 0`, `SEEK_END = 2`

### 4. Mach-O 64-bit Container, W^X Segments & Explicit Bans (`0x3037_1000 .. 0x3037_1FFF`)

- **Required Load Commands (`0x3037_1000..1009`, root `0x3037_10FF`):** `LC_SEGMENT_64 (0x19)`, `LC_DYLD_CHAINED_FIXUPS (0x80000034)`, `LC_DYLD_EXPORTS_TRIE (0x80000033)`, `LC_SYMTAB (0x2)`, `LC_DYSYMTAB (0xB)`, `LC_LOAD_DYLINKER (0xE)`, single `LC_LOAD_DYLIB (0xC)`, `LC_MAIN (0x80000028)`, `LC_BUILD_VERSION (0x32, macos 14.0)`, and deterministic ad-hoc `LC_CODE_SIGNATURE (0x1D, CS_ADHOC | CS_LINKER_SIGNED = 0x00020002)` so Apple Silicon does not `SIGKILL` unsigned executables.
- **5 W^X 16 KiB-Aligned Segments (`0x3037_1100..1104`, root `0x3037_11FF`):** `__PAGEZERO` (`0/0`), `__TEXT` (`R|X = 5`), `__DATA_CONST` (`R|W = 3`, `SG_READ_ONLY = 0x10` locked read-only by `dyld` after `__got` fixups), `__DATA` (`R|W = 3`), `__LINKEDIT` (`R = 1`).
- **Hard Bans (`0x3037_1200..1202`, root `0x3037_12FF`):**
  1. Raw `SVC #0` (`0xD4000001`) — banned; all OS calls go through `libSystem.B.dylib` GOT stubs.
  2. Platform register `x18` (`18`) — globally reserved; zero reads or writes.
  3. Plain `_fsync` — banned for `FsFsyncFile`/`FsFsyncDir` (negative control in `PR-64` Step 2 MUST reject `_fsync` in favor of `_fcntl(fd, 51, 0)`).
- **Top-level Bundle (`0x3037_1FFF`, `DARWIN_ARM64_ABI_SPEC`):** Balanced tuple tying together all metadata, calling-convention rules, Mach-O header, and all 5 balanced tables.

## Verification Tiers & Honest Boundaries

- **Tier D (Linux build host):** `abi.hol` parsed, byte-exact round-tripped, 1-byte body/pin tamper-tested, closedness/type/depth verified via `holw_sdk::v2`; `PR-64` Step 2 adds offline Mach-O 64-bit structural/ABI/durability validators and `_fsync`/`X18`/`SVC_0` negative controls.
- **Tier C (CI `macos-14` runner, `PR-66` Step 3):** Native `otool -L`, `codesign --verify`, and `Seats`/`DurableStore` (`F_FULLFSYNC`) execution smoke tests.
- **Stays unproven:** Physical Apple NVMe drive capacitor honesty under sudden power loss remains an empirical hardware property outside software proof.
